import SurrealAnalysis.Ordinals.OmegaExamples
import SurrealAnalysis.Limits.NumericalLimit

/-! B041 and B084. Pointwise order neighborhoods in a single structure.
The corrected displays are consequences of a small part of the proposed theory. -/
noncomputable section
universe u
namespace Dissertation.Limits
open Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047

section Internal
variable {K : Type*} [LinearOrderedCommRing K] {F : K → K}

/-- The two retained displays with their original quantifier order. -/
def OldContinuous (F : K → K) :=
  ∀ x y : K, ∀ s > 0, ∃ t > 0, |x-y| < t → |F x - F y| < s

def OldDiscontinuous (F : K → K) :=
  ∀ x y : K, ∃ s > 0, x ≠ y → s < |F x - F y|

def AtPoint (F : K → K) (x : K) :=
  ∀ s > 0, ∃ t > 0, ∀ y, |x-y| < t → |F x - F y| < s

def FailsAt (F : K → K) (x : K) :=
  ∃ s > 0, ∀ t > 0, ∃ y, |x-y| < t ∧ s ≤ |F x - F y|

theorem old_continuous (F : K → K) : OldContinuous F := by
  intro x y s hs
  by_cases h : x = y
  · subst y
    exact ⟨1,one_pos,fun _ => by simpa⟩
  · exact ⟨|x-y|,abs_sub_pos.mpr h,fun k => (lt_irrefl _ k).elim⟩

theorem old_implies_injective (h : OldDiscontinuous F) : Function.Injective F := by
  intro x y e
  by_contra ne
  obtain ⟨s,hs,w⟩ := h x y
  have u := w ne
  rw [e,sub_self,abs_zero] at u
  exact hs.not_le u.le

theorem old_iff_injective (between : ∀ x y : K, x < y → ∃ z, x < z ∧ z < y) :
    OldDiscontinuous F ↔ Function.Injective F := by
  refine ⟨old_implies_injective,fun h x y => ?_⟩
  by_cases e : x = y
  · exact ⟨1,one_pos,fun ne => (ne e).elim⟩
  obtain ⟨s,hs,w⟩ := between _ _ (abs_sub_pos.mpr (h.ne e))
  exact ⟨s,hs,fun _ => w⟩

theorem negation (F : K → K) (x : K) : ¬ AtPoint F x ↔ FailsAt F x := by
  unfold AtPoint FailsAt
  push_neg
  rfl

/-- Axioms 2 and 3. Positivity, strict increase and positive surjectivity.
The lower preimage is taken only when the lower endpoint is positive. -/
theorem exp_continuous (pos : ∀ x, 0 < F x) (inc : StrictMono F)
    (ontoPos : ∀ v, 0 < v → ∃ y, F y = v) (x : K) : AtPoint F x := by
  intro s hs
  obtain ⟨v,ev⟩ := ontoPos (F x+s) (add_pos (pos x) hs)
  have xv : x < v := inc.lt_iff_lt.mp (ev.symm ▸ lt_add_of_pos_right (F x) hs)
  have lower : ∃ d > 0, ∀ y, |x-y| < d → F x - s < F y := by
    by_cases hp : 0 < F x - s
    · obtain ⟨u,eu⟩ := ontoPos _ hp
      have ux : u < x := inc.lt_iff_lt.mp (eu.trans_lt (sub_lt_self _ hs))
      refine ⟨x-u,sub_pos.mpr ux,fun y h => ?_⟩
      rw [← eu]
      exact inc (by have := (abs_sub_lt_iff.mp h).1; linarith)
    · exact ⟨1,one_pos,fun y _ => (le_of_not_gt hp).trans_lt (pos y)⟩
  obtain ⟨d,hd,k⟩ := lower
  refine ⟨min d (v-x),lt_min hd (sub_pos.mpr xv),fun y h => ?_⟩
  obtain ⟨i,j⟩ := lt_min_iff.mp h
  have up : F y < F x + s :=
    (inc (show y < v by have := (abs_sub_lt_iff.mp j).2; linarith)).trans_eq ev
  exact abs_sub_lt_iff.mpr ⟨sub_lt_comm.mp (k y i),sub_lt_iff_lt_add'.mpr up⟩

/-- Use x+h for every positive h below t. The output threshold never depends on t. -/
theorem omega_witness (pos : ∀ x, 0 < F x)
    (jump : ∀ x y, x < y → F x * 2 < F y)
    (x h t : K) (hp : 0 < h) (ht : h < t) :
    0 < F x ∧ 0 < |x-(x+h)| ∧ |x-(x+h)| < t ∧ F x < |F x - F (x+h)| := by
  have j := jump x (x+h) (lt_add_of_pos_right _ hp)
  have a : |x-(x+h)| = h := by rw [abs_sub_comm,add_sub_cancel_left,abs_of_pos hp]
  rw [a,abs_sub_comm (F x)]
  exact ⟨pos x,hp,ht,lt_of_lt_of_le (by linarith : F x < F (x+h)-F x) (le_abs_self _)⟩

theorem omega_fails (small : ∀ t : K, 0 < t → ∃ h, 0 < h ∧ h < t)
    (pos : ∀ x, 0 < F x) (jump : ∀ x y, x < y → F x * 2 < F y)
    (x : K) : FailsAt F x := by
  refine ⟨F x,pos x,fun t ht => ?_⟩
  obtain ⟨h,hp,hu⟩ := small t ht
  have w := omega_witness pos jump x h t hp hu
  exact ⟨x+h,w.2.2.1,w.2.2.2.le⟩

/-- The needed positivity already follows from 4 and 6. -/
theorem omega_positive (unit : F 0 = 1) (mul : ∀ x y, F (x+y) = F x * F y)
    (inc : StrictMono F) (x : K) : 0 < F x := by
  have pos (y) (hy : 0 ≤ y) : 0 < F y :=
    (show (0 : K) < F 0 by rw [unit]; exact one_pos).trans_le (inc.monotone hy)
  rcases le_total 0 x with p|p
  · exact pos x p
  · have k : 0 < F x * F (-x) := by rw [← mul,add_neg_cancel,unit]; exact one_pos
    exact pos_of_mul_pos_left k (pos _ (neg_nonneg.mpr p)).le

theorem consequence_19 (small : ∀ t : K, 0 < t → ∃ h, 0 < h ∧ h < t)
    (unit : F 0 = 1) (mul : ∀ x y, F (x+y) = F x * F y)
    (inc : StrictMono F) (jump : ∀ x y, x < y → F x * 2 < F y) (x : K) :
    ¬ AtPoint F x :=
  (negation F x).mpr (omega_fails small (omega_positive unit mul inc) jump x)
end Internal

theorem half_step {K : Type*} [LinearOrderedField K] {F : K → K}
    (unit : F 0 = 1) (mul : ∀ x y, F (x+y) = F x * F y)
    (inc : StrictMono F) (jump : ∀ x y, x < y → F x * 2 < F y)
    (x t : K) (ht : 0 < t) :
    0 < F x ∧ 0 < |x-(x+t/2)| ∧ |x-(x+t/2)| < t ∧ F x < |F x - F (x+t/2)| :=
  omega_witness (omega_positive unit mul inc) jump x (t/2) t
    (half_pos ht) (half_lt_self ht)

/-- Domination of every natural multiple, on the defined omega map. -/
theorem scale_jump {x y : Surreal.{u}} (xy : x < y) (n : ℕ) :
    omegaMap x * n < omegaMap y := by
  let d := (onto x).choose
  let e := (onto y).choose
  have l : d.val < e.val := om_strict xy
  apply lt_of_not_ge
  intro k
  apply Scale.smaller l
  refine ⟨n,?_⟩
  rw [abs_of_pos e.pos,abs_of_pos d.pos,mul_comm]
  exact k

theorem om_pos (x : Surreal.{u}) : 0 < omegaMap x := (onto x).choose.pos

theorem omega_discontinuous (x : Surreal.{u}) : ¬ AtPoint omegaMap x := by
  apply (negation _ _).mpr
  exact omega_fails (fun _ h => dense h) om_pos
    (fun _ _ h => by simpa using scale_jump h 2) x

/-- The original two test formulas hold together even for omega. -/
theorem old_omega : OldContinuous omegaMap.{u} ∧ OldDiscontinuous omegaMap.{u} :=
  ⟨old_continuous _,(old_iff_injective fun _ _ h => dense h).mpr om_strict.injective⟩

/-- The absolute difference is positive infinitesimal. -/
theorem negative_pair :
    let z : Surreal.{u} := |omegaMap (-1) - omegaMap (-2)|
    0 < z ∧ ∀ n : ℕ, z * n < 1 := by
  have p : (0 : Surreal.{u}) < omegaMap (-1) - omegaMap (-2) :=
    sub_pos.mpr (om_strict (by norm_num))
  dsimp only
  rw [abs_of_pos p]
  refine ⟨p,fun n => ?_⟩
  have k := scale_jump (show (-1 : Surreal.{u}) < 0 by norm_num) n
  rw [om_zero] at k
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (om_pos _).le) (Nat.cast_nonneg n)).trans_lt k
end Dissertation.Limits
