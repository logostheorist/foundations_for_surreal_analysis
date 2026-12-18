import SurrealAnalysis.RecursiveBounds.RecursiveSharpness

/-! The two-schema restriction in the closing paragraph of Addendum 12. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.TwoSchemata
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.SurdReview.Sharp
local notation "ι" => Ordinal.toSurreal

def index (x : Surreal.{u}) : ℕ := if ι 1 ≤ x then 1 else 0
def value (x : Surreal.{u}) := ι (Order.succ (c (index x)))
def options (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | z = ι (c 0) ∨ ∃ y ∈ A.L,
    z = if ι 1 ≤ x then gate 0 (c 1) (-value y) else 0},∅⟩

theorem seed (x : Surreal.{u}) : ι (c 0) < value x :=
  toSurreal.strictMono ((strict.monotone (Nat.zero_le _)).trans_lt (Order.lt_succ _))

theorem cut {x : Surreal.{u}} {A : Sides.{u}} (p : Presents A x) :
    Presents (options x A) (value x) := by
  have g (y : Surreal.{u}) : gate 0 (c 1) (-value y) = ι (c 1) := by
    rw [gate,neg_neg,if_pos (seed y).le]
  refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
  · rintro _ (rfl|⟨y,_,rfl⟩)
    · exact seed x
    split
    next h =>
      rw [g,value,index,if_pos h]
      exact toSurreal.strictMono (Order.lt_succ _)
    next => exact (Dissertation.B049.nonneg _).trans_lt (seed x)
  · intro z hz
    rw [value,length_ordinal]
    apply Order.succ_le_iff.mpr
    apply toSurreal.lt_iff_lt.mp
    refine (hz.1 _ ?_).trans_le (le_length z)
    unfold index
    split
    next h =>
      have ex : ∃ y, y ∈ A.L := by
        by_contra! no
        have short := p.2 (ι 0) ⟨fun y hy => False.elim (no y hy),
          fun y hy => (toSurreal.strictMono zero_lt_one).trans (h.trans_lt (p.1.2 y hy))⟩
        rw [length_ordinal] at short
        exact (zero_lt_one.trans_le (toSurreal.le_iff_le.mp (h.trans (le_length x)))).not_le short
      obtain ⟨y,hy⟩ := ex
      exact .inr ⟨y,hy,by rw [if_pos h,g]⟩
    next => exact .inl rfl

theorem rank : VR value.{u} = ↑(omega0.{u}+1) := by
  have bound : Bound value.{u} (omega0+1) := by
    intro d x _
    apply (rho_le_length _).trans_lt
    rw [value,length_ordinal]
    have lo : index x < 2 := by unfold index; split <;> decide
    have hi : c.{u} 3 ≤ topHeight := cofinal ▸ Ordinal.le_iSup c.{u} 3
    exact (Order.succ_le_iff.mpr (strict lo)).trans_lt
      ((strict (show 2 < (3:ℕ) by decide)).trans_le
        (hi.trans ((phi_normal _).monotone (Ordinal.zero_le d))))
  apply vr_eq_of_bound_and_witness (gamma := 0) bound
  apply rank_eq_of_least
  refine ⟨bound 0,?_⟩
  intro b hb
  by_contra! lt
  have test := length_lt_of_rho_lt (height_fixed _ _) (hb (ι 1)
    (by rw [length_ordinal]; exact one_lt_phi zero_lt_one _))
  rw [value,length_ordinal,index,if_pos le_rfl] at test
  have l : phi (omega0.{u}+1) 0 ≤ c 1 := by
    rw [step 0]
    exact (phi_normal _).monotone (Ordinal.zero_le _)
  exact test.not_le ((phi_index_mono 0 (Order.succ_le_iff.mpr lt)).trans
    (l.trans (Order.le_succ _)))

end Dissertation.Phase2.Signs.TwoSchemata
