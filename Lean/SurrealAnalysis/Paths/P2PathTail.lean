import SurrealAnalysis.Paths.P2PathQuotient
import SurrealAnalysis.Paths.P2PathSums

/-! Shift a live path at any common atomic hit. The new ambient
number may change provided it contains the shifted initial term. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "Atom" => LogAtomic logValue
variable {x y : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}

theorem hit_after (h : Pre d) {P : Branch x} (a : value d P ≠ 0) (n : ℕ) :
    ∃ i ≥ n, Atom (P.val i) := by
  have t : ∃ j, Atom (P.val j) := by
    by_contra e
    exact a (never d P (not_exists.mp e))
  obtain ⟨j,m⟩ := t
  exact ⟨max j n,le_max_right _ _,(persistent h P m (le_max_left j n)).1⟩

def shiftTo (P : Branch x) (m : P.val 1 ∈ terms y) : Branch y :=
  ⟨fun i => P.val (i+1),m,fun i => P.property.2 (i+1)⟩

theorem value_step (h : Pre d) {P : Branch x} (a : value d P ≠ 0)
    (Q : Branch y) (s : ∀ i, Q.val i = P.val (i+1)) :
    value d P = P.val 0 * value d Q := by
  obtain ⟨_|j,l,t⟩ := hit_after h a 1
  · omega
  have u : Atom (Q.val j) := by rwa [s]
  rw [at_hit h P _ t,at_hit h Q _ u,contribution,contribution,Finset.prod_range_succ']
  simp only [s]
  ring

def source (P : Branch x) : ℕ → Surreal.{u}
  | 0 => x
  | i+1 => ell (P.val i)

def suffix (P : Branch x) (i : ℕ) : Branch (source P i) :=
  ⟨fun n => P.val (i+n),by
    change P.val i ∈ terms (source P i)
    cases i with
    | zero => exact P.property.1
    | succ i => exact P.property.2 i,
    fun n => P.property.2 (i+n)⟩

def tailValue (d : Surreal.{u} → Surreal.{u}) (P : Branch x) (i : ℕ) :=
  value d (suffix P i)

theorem tail_zero (P : Branch x) : tailValue d P 0 = value d P := by
  have t : (suffix P 0 : Branch x) = P :=
    Subtype.ext (funext fun i => congrArg P.val (zero_add i))
  exact congrArg (value d) t

theorem next_suffix (P : Branch x) (i j : ℕ) :
    (suffix P (i+1)).val j = (suffix P i).val (j+1) := by
  change P.val (i+1+j) = P.val (i+(j+1))
  rw [show i+1+j = i+(j+1) by omega]

theorem live_tail (h : Pre d) {P : Branch x} (a : value d P ≠ 0) (i : ℕ) :
    tailValue d P i ≠ 0 ∧ tailValue d P i = P.val i * tailValue d P (i+1) := by
  have b : tailValue d P i ≠ 0 := by
    induction i with
    | zero => rwa [tail_zero]
    | succ i ih =>
      have e := value_step (P := suffix P i) h ih (suffix P (i+1)) (next_suffix P i)
      intro z
      apply ih
      change tailValue d P i = P.val i * tailValue d P (i+1) at e
      rw [e,z,mul_zero]
  exact ⟨b,value_step (P := suffix P i) h b (suffix P (i+1)) (next_suffix P i)⟩

theorem tail_hit (h : Pre d) {P : Branch x} {i : ℕ} (t : Atom (P.val i)) :
    tailValue d P i = d (P.val i) := by
  have k : Atom ((suffix P i).val 0) := t
  rw [tailValue,at_hit h _ 0 k,contribution,Finset.prod_range_zero,one_mul]
  rfl

end Dissertation.Phase2.Paths
