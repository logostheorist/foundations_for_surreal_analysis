import SurrealAnalysis.Paths.P2PathChain
import SurrealAnalysis.Paths.P2PreDerivative
import SurrealAnalysis.Atomic.P2ExpPair

/-! Theorem 61. Use any coordinate distinguishing the first two paths.
A rank drop permits a fresh choice. At equal rank keep the whole sequence
and decrease this coordinate by one. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "Atom" => LogAtomic logValue
variable {x y z : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}
variable {P : Branch x} {Q : Branch y} {i : ℕ}
open Truncations Dissertation.GeneralRank
variable {f : Surreal.{u} → Ordinal.{u}} {A : ℕ → Branch x}

theorem Bad.difference (t : Bad d A) : ∃ m, (A 0).val m ≠ (A 1).val m := by
  by_contra! k
  exact Nat.zero_ne_one (t.inj (Subtype.ext (funext k)))

theorem coordinate_descent (h : Pre d) (r : IsRank (Strict (expRelated candidate)) f)
    (ih : ∀ z, f z < f x → ∀ B : ℕ → Branch z, Bad d B → False)
    (m : ℕ) (t : Bad d A) (w : (A 0).val m ≠ (A 1).val m) : False := by
  induction m generalizing x A <;> (
    obtain ⟨g,s,b,l⟩ := select_terms A
    have u := (A (g 0)).property.1
    have v := ranks native_data r u
    rcases (v.1.trans v.2).lt_or_eq with q|q
    · obtain ⟨B,k,_⟩ := (t.reindex s).shift h l
      exact ih _ q B k
    have c (i : ℕ) : (A i).val 0 = (A (g 0)).val 0 :=
      same_term (A i).property.1 u (b i) (last_minimum r u q (A i).property.1)
    have e (i j : ℕ) : (A i).val 0 = (A j).val 0 := (c i).trans (c j).symm
    first
    | exact w (e 0 1)
    | obtain ⟨B,k,z⟩ := t.shift h (fun i j _ => by rw [e i j]; exact Dom.refl _)
      rw [← e 0 (g 0)] at q
      rename_i recStep
      exact recStep (fun y p => ih y (p.trans_eq q)) k (by rwa [z,z]))

open Ordinal _root_.Order in
theorem no_bad (h : Pre d) (r : IsRank (Strict (expRelated candidate)) f)
    (x : Surreal.{u}) (A : ℕ → Branch x) (t : Bad d A) : False := by
  induction x using (InvImage.wf f wellFounded_lt).induction with
  | h x ih =>
    obtain ⟨m,w⟩ := t.difference
    exact coordinate_descent h r ih m t w

theorem chain_exclusion (h : Pre d) (r : IsRank (Strict (expRelated candidate)) f)
    (x : Surreal.{u}) : NoChain (value d (x := x)) := by
  intro A i a l
  apply no_bad h r x A
  refine ⟨i,a,?_⟩
  intro j k t
  induction k,t using Nat.le_induction with
  | base => exact Dom.refl _
  | succ k _ ih => exact ih.trans (l k)

theorem path_summability (h : Pre d) (r : IsRank (Strict (expRelated candidate)) f)
    (x : Surreal.{u}) : Summation.Summable (value d (x := x)) :=
  summable (single_value h) (chain_exclusion h r x)

theorem bm_summability (s : Concrete.Laws.{u})
    (r : IsRank (Strict (expRelated candidate)) f) (x : Surreal.{u}) :
    Summation.Summable (value (bm (atomic_base s)) (x := x)) :=
  path_summability (bm_pre s native_data) r x

theorem atomic_exp {a : Surreal.{u}} (p : Atom a) : Atom (candidate a) := by
  constructor
  · intro n
    exact (p.1 n).trans ((lt_add_of_pos_right a zero_lt_one).trans_le (Concrete.tangent_le a))
  intro n
  cases n with
  | zero =>
    have t : PurelyInfinite a := by
      obtain ⟨b,k⟩ := p.2 0
      change a = omegaMap b at k
      have g : 0 < b := by
        apply Dissertation.CutReview.om_strict.lt_iff_lt.mp
        rw [← k]
        rw [Dissertation.CutReview.om_zero]; exact large_one p.1
      rw [k]
      exact pure_omega g
    obtain ⟨e,v⟩ := pure_scale t
    exact ⟨power e,v.trans (scale_value e).symm⟩
  | succ n =>
    rw [Function.iterate_succ_apply,log_exp]
    exact p.2 n

theorem native_pre (k : ∀ a : Ordinal.{u}, Atom (base a))
    : Pre (bm k) :=
  pre_of_laws k native_data addition (fun _ => atomic_exp)

theorem native_summability (k : ∀ a : Ordinal.{u}, Atom (base a))
    (r : IsRank (Strict (expRelated candidate)) f) (x : Surreal.{u}) :
    Summation.Summable (value (bm k) (x := x)) :=
  path_summability (native_pre k) r x

theorem native_extension (k : ∀ a : Ordinal.{u}, Atom (base a))
    (p : Atom x) :
    Summation.total (atom_sum (native_pre k) p).1 = bm k x :=
  extension (native_pre k) p

end Dissertation.Phase2.Paths
