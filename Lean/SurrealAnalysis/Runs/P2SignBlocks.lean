import SurrealAnalysis.Runs.P2SignReduction
import SurrealAnalysis.Trees.P2SignPairsSum

/-! The ordinary ordinal sum of the actual sign blocks of the collected
normal form. This needs the partition of positions, not an estimate of
individual block lengths. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Blocks
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 (supportScan nu)
open Dissertation.B060 (length)
open Ordinal Order

variable (x : Surreal.{u}) {i j : Ordinal.{u}}

def key (i : Ordinal.{u}) (h : i < nu x) := ((supportScan x).full i h).choose

theorem key_spec (h : i < nu x) :
    key x i h ∈ active x ∧ (supportScan x).before (key x i h) = i :=
  ((supportScan x).full i h).choose_spec

def stopAt (i : Ordinal.{u}) :=
  if h : i < nu x then length ((key x i h).strict.trunc x) else length x

def boundary (i : Ordinal.{u}) :=
  ⨆ k : Set.Iio i, stopAt x k.val

def blockWidth (i : Ordinal.{u}) := stopAt x i - boundary x i

theorem stop_key {e : Scale.{u}} (h : e ∈ active x) :
    stopAt x ((supportScan x).before e) = length (e.strict.trunc x) := by
  have lt : (supportScan x).before e < nu x := (supportScan x).inside e h
  have eq : key x _ lt = e := by
    obtain ⟨a,b⟩ := key_spec x lt
    exact ext_val (le_antisymm
      (le_of_not_gt fun g => ((supportScan x).step _ _ a g).ne b)
      (le_of_not_gt fun g => ((supportScan x).step _ _ h g).ne b.symm))
  rw [stopAt,dif_pos lt,eq]

theorem boundary_le (i : Ordinal.{u}) : boundary x i ≤ length x := by
  apply Ordinal.iSup_le
  intro k
  rw [stopAt]
  split
  · exact Ball.shorter _ _
  · exact le_rfl

theorem boundary_all : boundary x (nu x) = length x := by
  refine (boundary_le x _).antisymm (le_of_not_gt fun t => ?_)
  obtain ⟨e,h,_⟩ := coverage x t
  have a := Ordinal.le_iSup (fun j : Set.Iio (nu x) => stopAt x j.val)
    ⟨_,(supportScan x).inside e h.active⟩
  exact h.2.not_le ((stop_key x h.active).symm.trans_le a)

theorem boundary_key (h : i < nu x) :
    boundary x i = length ((key x i h).weak.trunc x) := by
  let e := key x i h
  obtain ⟨a,b⟩ := key_spec x h
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro j
    have l := j.property.trans h
    obtain ⟨p,q⟩ := key_spec x l
    rw [stopAt,dif_pos l]
    exact ordered ((supportScan x).ordered _ p _ a (q.trans_lt (j.property.trans_eq b.symm))) _
  · apply le_of_not_gt
    intro t
    obtain ⟨d,p,_⟩ := coverage x (t.trans_le (e.weak.shorter x))
    have l : e.val < d.val := by
      rcases lt_trichotomy e.val d.val with l|l|l
      · exact l
      · have eq := ext_val l
        exact False.elim (t.not_le (show length (e.weak.trunc x) ≤ boundary x i by
          rw [eq]; exact p.1))
      exact False.elim (t.not_le ((term_prefix e x).1.trans ((ordered l x).trans p.1)))
    have u : (supportScan x).before d < i := ((supportScan x).step d e p.active l).trans_eq b
    have g := Ordinal.le_iSup (fun j : Set.Iio i => stopAt x j.val) ⟨_,u⟩
    exact p.2.not_le ((stop_key x p.active).symm.trans_le g)

theorem width_pos (h : i < nu x) : boundary x i < stopAt x i := by
  rw [boundary_key _ h,stopAt,dif_pos h]
  exact grows (key_spec x h).1

theorem boundary_succ (h : i < nu x) : boundary x (succ i) = stopAt x i := by
  refine le_antisymm (Ordinal.iSup_le ?_)
    (Ordinal.le_iSup (fun j : Set.Iio (succ i) => stopAt x j.val) ⟨_,lt_succ i⟩)
  intro j
  rcases (lt_succ_iff.mp (show j.val < succ i from j.property)).eq_or_lt with e|g
  · exact (congrArg (stopAt x) e).le
  exact (Ordinal.le_iSup (fun k : Set.Iio i => stopAt x k.val) ⟨_,g⟩).trans (width_pos x h).le

theorem boundary_sum (h : i ≤ nu x) : ordinalSum (blockWidth x) i = boundary x i := by
  induction i using Ordinal.limitRecOn with
  | H₁ =>
    rw [sum_zero]
    exact (Ordinal.zero_le _).antisymm (Ordinal.iSup_le fun k =>
      False.elim (k.property.not_le (Ordinal.zero_le k.val)))
  | H₂ i ih =>
    have l := succ_le_iff.mp h
    rw [sum_succ,ih l.le,blockWidth,Ordinal.add_sub_cancel_of_le (width_pos x l).le,
      boundary_succ x l]
  | H₃ i l ih =>
    rw [sum_limit _ _ l]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro j
      rw [ih j j.property (j.property.le.trans h)]
      exact Ordinal.iSup_le fun k => Ordinal.le_iSup
        (fun s : Set.Iio i => stopAt x s.val) ⟨k.val, (show k.val < j.val from k.property).trans (show j.val < i from j.property)⟩
    · apply Ordinal.iSup_le
      intro j
      have lt := l.succ_lt j.property
      have a := ih _ lt (lt.le.trans h)
      rw [boundary_succ x (j.property.trans_le h)] at a
      exact a.ge.trans (Ordinal.le_iSup (fun k : Set.Iio i => ordinalSum (blockWidth x) k) ⟨_,lt⟩)

theorem actual_sum : length x = ordinalSum (blockWidth x) (nu x) :=
  (boundary_all x).symm.trans (boundary_sum x le_rfl).symm

end Dissertation.Phase2.Signs.Blocks
