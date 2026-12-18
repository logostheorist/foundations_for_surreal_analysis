import SurrealAnalysis.BirthdayFields.P2CuestaWeights

/-! A single dominant Taylor index controls an entire tail.
Choose the smallest index ever attaining the maximum. Decreasing
the scale strictly demotes all larger indices. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

open Dissertation.B045 Dissertation.B047
open Dissertation.B045.Scale (coeff active)
open Ordinal _root_.Order
open scoped Classical NaturalOps
open Dissertation.Phase2.Summation
variable {D : Ordinal.{u}} {d e f : Scale.{u}}

open Polynomial
open Dissertation.Phase2.Witness.Hull (Over RootClosed all_coeff)
variable {p q : Polynomial Surreal.{u}} {i j : ℕ} {a b : Surreal.{u}}

def MaximumAt (p : Polynomial Surreal.{u}) (a : Surreal.{u}) (i : ℕ) :=
  i ∈ p.support ∧ ∀ j ∈ p.support, Weight p a j ≤ Weight p a i

theorem maximum_exists (n : p ≠ 0) (a : Surreal.{u}) : ∃ i, MaximumAt p a i :=
  p.support.exists_max_image (Weight p a) (support_nonempty.2 n)

theorem smaller_weight (h : MaximumAt p a i) (l : b < a) (m : j ∈ p.support) (t : i < j) :
    Weight p b j < Weight p b i := by
  have k := nsmul_lt_nsmul_left (sub_pos.2 l) t
  rw [nsmul_sub,nsmul_sub] at k
  have u := h.2 _ m
  unfold Weight at u ⊢
  linarith

theorem tail_top (n : p ≠ 0) (nx : x ≠ 0) :
    ∃ e ∈ active x, ∃ i, ∀ d ∈ active x, d.val < e.val → TopIndex p (power d) i := by
  let P (i : ℕ) := ∃ e ∈ active x, MaximumAt p (power e) i
  have s : ∃ i, P i := by
    obtain ⟨e,m⟩ := Scale.separation nx
    obtain ⟨i,k⟩ := maximum_exists n (power e)
    exact ⟨i,e,m,k⟩
  let i := Nat.find s
  obtain ⟨e,m,t⟩ := Nat.find_spec s
  refine ⟨e,m,i,?_⟩
  intro d hd l
  have lt := power_lt.2 l
  obtain ⟨j,r⟩ := maximum_exists n (power d)
  have ki : i = j :=
    (Nat.find_min' s (show P j from ⟨d,hd,r⟩)).antisymm (le_of_not_gt fun b =>
      (smaller_weight t lt r.1 b).not_le (r.2 _ t.1))
  subst j
  refine ⟨r.1,?_⟩
  intro k a ne
  apply lt_of_le_of_ne (r.2 _ a)
  intro eq
  have mx : MaximumAt p (power d) k := ⟨a,fun j c => (r.2 j c).trans_eq eq.symm⟩
  have lk : i < k := lt_of_le_of_ne (Nat.find_min' s (show P k from ⟨d,hd,mx⟩)) ne.symm
  exact (smaller_weight t lt a lk).ne eq

variable {F : Subfield Surreal.{u}}

theorem over_hasse (h : Over (F : Set Surreal) p) (j : ℕ) :
    Over (F : Set Surreal) (hasseDeriv j p) := by
  intro n _
  rw [hasseDeriv_coeff]
  exact F.mul_mem (natCast_mem _ _) (all_coeff F h _)

theorem eval_over (h : Over (F : Set Surreal) p) (m : x ∈ F) : p.eval x ∈ F := by
  rw [eval_eq_sum]
  exact F.sum_mem (fun i b => F.mul_mem (h i b) (F.pow_mem m _))

theorem over_taylor (h : Over (F : Set Surreal) p) (m : x ∈ F) :
    Over (F : Set Surreal) (taylor x p) := by
  intro n _
  rw [taylor_coeff]
  exact eval_over (over_hasse h _) m

theorem taylor_shift (p : Polynomial Surreal.{u}) (x : Surreal.{u}) (i j : ℕ) :
    (taylor x (hasseDeriv j p)).coeff i =
      ((i+j).choose i : Surreal) * (taylor x p).coeff (i+j) := by
  rw [taylor_coeff,taylor_coeff,← LinearMap.comp_apply,hasseDeriv_comp,
    LinearMap.smul_apply,eval_smul,nsmul_eq_mul]

theorem shift_live :
    i ∈ (taylor x (hasseDeriv j p)).support ↔ i+j ∈ (taylor x p).support := by
  rw [mem_support_iff,mem_support_iff,taylor_shift,mul_ne_zero_iff]
  exact and_iff_right (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right i j)).ne')

theorem shift_weight (m : i ∈ (taylor x (hasseDeriv j p)).support) (a : Surreal.{u}) :
    Weight (taylor x (hasseDeriv j p)) a i + j • a = Weight (taylor x p) a (i+j) := by
  unfold Weight
  have b := Nat.choose_pos (Nat.le_add_right i j)
  rw [taylor_shift,ind_mul (Nat.cast_ne_zero.2 b.ne') (mem_support_iff.1 (shift_live.1 m)),
      index_nat b,zero_add,add_assoc,add_smul]

theorem TopIndex.lower (h : TopIndex (taylor x p) a (1+j)) :
    TopIndex (taylor x (hasseDeriv j p)) a 1 := by
  have l := shift_live.2 h.live
  refine ⟨l,?_⟩
  intro k m ne
  apply (add_lt_add_iff_right (j • a)).mp
  rw [shift_weight m,shift_weight l]
  exact h.wins _ (shift_live.1 m) (fun e => ne (Nat.add_right_cancel e))

theorem tail_linear (n : p ≠ 0) (nx : x ≠ 0) (r : p.eval x = 0)
    (o : Over (F : Set Surreal) p)
    (smaller : ∀ e ∈ active x, ∃ d ∈ active x, d.val < e.val) :
    ∃ e ∈ active x, ∃ q : Polynomial Surreal.{u}, Over (F : Set Surreal) q ∧
    ∀ d ∈ active x, d.val ≤ e.val → TopIndex (taylor x q) (power d) 1 := by
  have t : taylor x p ≠ 0 := fun u => n (taylor_injective x (u.trans (map_zero _).symm))
  obtain ⟨e,b,i,g⟩ := tail_top t nx
  obtain ⟨d,c,l⟩ := smaller e b
  cases i with
  | zero =>
    have h := mem_support_iff.1 (g _ c l).live
    rw [taylor_coeff_zero] at h
    exact (h r).elim
  | succ j =>
    rw [Nat.add_comm j 1] at g
    exact ⟨d,c,_,over_hasse o j,fun _ k u => (g _ k (u.trans_lt l)).lower⟩

end Dissertation.Phase2.Cuesta.Ehrlich
