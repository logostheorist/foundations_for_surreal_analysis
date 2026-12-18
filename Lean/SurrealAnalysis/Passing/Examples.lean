import SurrealAnalysis.Passing.Passing

noncomputable section
universe u
namespace Dissertation.Passing
open Ordinal Dissertation.B045 Dissertation.B047
open Dissertation.B049 Dissertation.SurdReview
local notation "ι" => Ordinal.toSurreal

def W := ι (omega0.{u})

theorem W_large (k : ℕ) : (k : Surreal.{u}) < W := by
  rw [← cast]
  exact toSurreal.strictMono (nat_lt_omega0 k)

theorem W_index : Index W.{u} (ι 1) := by
  simpa only [opow_one] using ordinal_index (1 : Ordinal.{u})

theorem tail (k : ℕ) :
    0 < W.{u} - k ∧ Index (W.{u} - k) (ι 1) ∧ alpha (W.{u} - k) = omega0 := by
  have p := sub_pos.mpr (W_large.{u} k)
  have l : W.{u} - k ≤ W := sub_le_self _ (Nat.cast_nonneg _)
  have d : Dom W.{u} (W - k) := by
    have h := W_large.{u} (k+k)
    rw [Nat.cast_add] at h
    refine ⟨2,?_⟩
    rw [abs_of_pos ((Nat.cast_nonneg k).trans_lt (W_large k)),abs_of_pos p,Nat.cast_ofNat]
    linarith
  have i : Index (W.{u} - k) (ι 1) :=
    ⟨(posDom p.le l).trans W_index.1,W_index.2.trans d⟩
  have low := (run_iff p i).mpr (fixed _).ge
  rw [opow_one] at low
  exact ⟨p,i,(least l).antisymm low⟩

/-- Both leaders are 1. Neither interpretation of whether zero is a
natural number affects this example. -/
theorem equal_leaders :
    let a := W.{u} - 1
    let b := W.{u} - 2
    0 < a ∧ 0 < b ∧ Index a (ι 1) ∧ Index b (ι 1) ∧ Red b a ∧ ¬ MinusAfter 1 (ι (1 : Ordinal.{u})) := by
  have h := tail.{u} 1
  have k := tail.{u} 2
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h k
  refine ⟨h.1,k.1,h.2.1,k.2.1,cell_test.mpr ⟨by linarith,?_⟩,fun t => (minus_iff.mp t).2.false⟩
  rw [k.2.2]
  exact sub_lt_self _ zero_lt_one

theorem om_index (e : Surreal.{u}) : Index (omegaMap e) e :=
  ⟨Dom.refl _,Dom.refl _⟩

/-- With unequal leaders, the upper endpoint ω−1 still works for every
smaller leader strictly between 0 and 1. -/
theorem unequal_leaders {e : Surreal.{u}} (p : 0 < e) (q : e < 1) :
    MinusAfter 1 e ∧ Red (omegaMap e) (W - 1) := by
  have q' : e < ι (1 : Ordinal.{u}) := by rwa [emb_unit]
  have h : MinusAfter 1 e := by
    apply minus_iff.mpr
    refine ⟨(least q'.le).antisymm ?_,q'⟩
    have a : 0 < alpha e := toSurreal.lt_iff_lt.mp (by rw [emb_zero]; exact p.trans_le (major e))
    simpa only [Order.succ_eq_add_one,zero_add] using (Order.succ_le_iff.mpr a)
  have t := tail.{u} 1
  rw [Nat.cast_one] at t
  refine ⟨h,(different t.1 (om_pos e) t.2.1 (om_index e) q'.ne).mpr ⟨h,?_⟩⟩
  rw [opow_one]
  exact sub_lt_self _ zero_lt_one

theorem unequal_instance :
    ∃ e : Surreal.{u}, 0 < e ∧ e < 1 ∧ Red (omegaMap e) (W - 1) := by
  let e : Surreal.{u} := omegaMap (-1)
  have i := ordinal_index (0 : Ordinal.{u})
  rw [opow_zero,emb_unit,emb_zero] at i
  have l : e < 1 := cmp zero_lt_one (om_index _) i (neg_lt_zero.mpr zero_lt_one)
  exact ⟨e,om_pos _,l,(unequal_leaders (om_pos _) l).2⟩

/-- A common nonordinal leader forces a common minus for distinct
positive values. At the leader level strict comparison is impossible. -/
theorem common_nonordinal {a b e : Surreal.{u}} (pb : 0 < b) (ba : b < a)
    (ha : Index a e) (hb : Index b e) (ne : e < ι (alpha e)) :
    Red b a ∧ ¬ e < e := by
  have ax := cmp (ppos _) ha (ordinal_index _) ne
  have bx := (run_iff pb hb).mpr (le_refl (alpha e))
  exact ⟨cell_test.mpr ⟨ba,ax.trans_le (toSurreal.monotone bx)⟩,lt_irrefl _⟩

/-- The infinitesimal example works throughout a full interval, so the
choice of a nondyadic leading coefficient there can be made separately. -/
theorem infinitesimal_interval {a : Surreal.{u}} (lo : omegaMap (-1) < a)
    (hi : a < 2 * omegaMap (-1)) :
    Index a (-1) ∧ Red (omegaMap (-1)) a ∧ a < 1 := by
  have p : 0 < omegaMap (-1 : Surreal.{u}) := om_pos _
  have i : Index a (-1) := by
    refine ⟨⟨2,?_⟩,posDom p.le lo.le⟩
    rw [abs_of_pos (p.trans lo),abs_of_pos p,Nat.cast_ofNat]
    exact hi.le
  have neg : (-1 : Surreal.{u}) < ι (alpha (-1)) := (neg_lt_zero.mpr zero_lt_one).trans_le (nonneg _)
  have o := ordinal_index (0 : Ordinal.{u})
  rw [opow_zero,emb_unit,emb_zero] at o
  exact ⟨i,(common_nonordinal p lo i (om_index _) neg).1,
    cmp zero_lt_one i o (neg_lt_zero.mpr zero_lt_one)⟩

end Dissertation.Passing
