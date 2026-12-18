import SurrealAnalysis.BirthdayFields.P2CuestaLeaders
import Mathlib.Algebra.Polynomial.Taylor

/-! Tropical weights over the actual surreal field. A unique maximum
prevents cancellation. -/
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

def Weight (p : Polynomial Surreal.{u}) (a : Surreal.{u}) (i : ℕ) :=
  ind (p.coeff i) + i • a

structure TopIndex (p : Polynomial Surreal.{u}) (a : Surreal.{u}) (i : ℕ) : Prop where
  live : i ∈ p.support
  wins : ∀ j ∈ p.support, j ≠ i → Weight p a j < Weight p a i

def Lower (a x : Surreal.{u}) : Prop := x ≠ 0 → ind x < a

theorem Lower.add (h : Lower a x) (k : Lower a y) : Lower a (x+y) := by
  by_cases e : x = 0
  · rwa [e,zero_add]
  by_cases f : y = 0
  · rwa [f,add_zero]
  exact fun n => (ind_add e f n).trans_lt (max_lt (h e) (k f))

theorem Lower.sum {s : Finset ℕ} {f : ℕ → Surreal.{u}} (h : ∀ i ∈ s, Lower a (f i)) :
    Lower a (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Lower a) (fun _ _ => Lower.add) (fun n => (n rfl).elim) h

theorem Lower.absorb (h : Lower (ind y) x) (n : y ≠ 0) :
    x+y ≠ 0 ∧ ind (x+y) = ind y := by
  by_cases e : x = 0
  · rw [e,zero_add]
    exact ⟨n,rfl⟩
  have l := h e
  have ne : x+y ≠ 0 := by
    intro eq
    exact l.ne ((congrArg ind (eq_neg_of_add_eq_zero_left eq)).trans (ind_neg n))
  refine ⟨ne, ((ind_add e n ne).trans (max_le l.le le_rfl)).antisymm ?_⟩
  have k := ind_add ne (neg_ne_zero.2 e) (show x+y + -x ≠ 0 by simpa [add_comm x y])
  rw [ind_neg e,add_comm x y,add_assoc y x,add_neg_cancel,add_zero] at k
  rw [add_comm x y]
  exact (le_max_iff.1 k).resolve_right l.not_le

theorem weight_value (nx : x ≠ 0) (m : i ∈ p.support) :
    ind (p.coeff i * x^i) = Weight p (ind x) i := by
  rw [ind_mul (mem_support_iff.1 m) (pow_ne_zero _ nx),ind_pow nx]
  rfl

theorem TopIndex.eval (h : TopIndex p (ind x) i) (nx : x ≠ 0) :
    p.eval x ≠ 0 ∧ ind (p.eval x) = Weight p (ind x) i := by
  let f (j : ℕ) := p.coeff j * x^j
  have eq : p.eval x = (∑ j ∈ p.support.erase i, f j) + f i :=
    eval_eq_sum.trans (Finset.sum_erase_add _ f h.live).symm
  have n : f i ≠ 0 := mul_ne_zero (mem_support_iff.1 h.live) (pow_ne_zero _ nx)
  have l : Lower (ind (f i)) (∑ j ∈ p.support.erase i, f j) := by
    apply Lower.sum
    intro j m _
    obtain ⟨a,b⟩ := Finset.mem_erase.1 m
    rw [show ind (f j) = _ from weight_value nx b,show ind (f i) = _ from weight_value nx h.live]
    exact h.wins _ b a
  rw [eq,← weight_value nx h.live]
  exact l.absorb n

theorem weight_bound (nx : x ≠ 0) (h : ∀ i ∈ p.support, Weight p (ind x) i ≤ a)
    (m : p.eval x ≠ 0) : ind (p.eval x) ≤ a := by
  apply (ind_le_iff m).2
  rw [eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_induction _ (fun z => Dom z (omegaMap a)) (fun _ _ => Dom.add) (Dom.zero _)
  intro i b
  apply (ind_le_iff (mul_ne_zero (mem_support_iff.1 b) (pow_ne_zero _ nx))).1
  rw [weight_value nx b]
  exact h _ b

theorem index_nat {n : ℕ} (m : 0 < n) : ind (n : Surreal.{u}) = 0 := by
  have pn : 0 < (n : Surreal.{u}) := Nat.cast_pos.2 m
  rw [← ind_one,ind_eq_iff pn.ne',ind_one,Dissertation.CutReview.om_zero]
  exact ⟨⟨n,by simp [abs_of_pos pn]⟩,⟨1,by simpa [abs_of_pos pn] using
    (Nat.one_le_cast.2 m : (1 : Surreal.{u}) ≤ n)⟩⟩

theorem weight_solve (h : omega0 ^ D = D) (o : Over (Facts.epsilonField h : Set Surreal) p)
    (ne : i ≠ j) (w : Weight p a i = Weight p a j) : a ∈ Facts.epsilonField h := by
  let E := Facts.epsilonField h
  have c := index_mem h (all_coeff E o i)
  have d := index_mem h (all_coeff E o j)
  have n : (i : Surreal.{u}) - j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne ne)
  have ma : a = (ind (p.coeff j) - ind (p.coeff i)) / ((i : Surreal) - j) := by
    rw [eq_div_iff n]
    unfold Weight at w
    rw [nsmul_eq_mul,nsmul_eq_mul] at w
    linear_combination w
  rw [ma]
  exact E.div_mem (E.sub_mem d c) (E.sub_mem (natCast_mem _ _) (natCast_mem _ _))

theorem algebraic_index (h : omega0 ^ D = D) (o : Over (Facts.epsilonField h : Set Surreal) p)
    (n : p ≠ 0) (nx : x ≠ 0) (e : p.eval x = 0) : ind x ∈ Facts.epsilonField h := by
  obtain ⟨i,m,t⟩ := p.support.exists_max_image (Weight p (ind x)) (support_nonempty.2 n)
  by_contra bad
  have top : TopIndex p (ind x) i :=
    ⟨m, fun j k u => lt_of_le_of_ne (t j k) (fun eq => bad (weight_solve h o u eq))⟩
  exact (top.eval nx).1 e

end Dissertation.Phase2.Cuesta.Ehrlich
