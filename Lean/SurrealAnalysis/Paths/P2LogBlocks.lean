import SurrealAnalysis.Paths.P2Paths

/-! §6.7. The outer sum uses a bounded initial part of the negative
ordinal kappa sequence. Order its logarithm blocks lexicographically. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Signs.Atomic Signs.Atomic.Concrete Compounds.Exponential
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue
variable {x : Surreal.{u}}

theorem mono_support {a : Surreal.{u}} {e : Scale.{u}}
    (h : ∃ b, a = omegaMap b) (k : Scale.coeff a e ≠ 0) : a = e.val := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨s,rfl⟩ := Dissertation.B047.onto b
  rw [scale_value,Cuesta.coeff_of_scale] at k
  rw [scale_value]
  by_contra q
  exact k (if_neg q)

theorem decreasing_sum {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {f : I → Surreal.{u}} (dec : StrictAnti f) (m : ∀ i, ∃ b, f i = omegaMap b) :
    Summation.Summable f := by
  have find (e : Summation.unionSupport f) : ∃ i, f i = e.val.val := by
    obtain ⟨i,k⟩ := Summation.mem_union.mp e.property
    exact ⟨i,mono_support (m i) k⟩
  choose index hi using find
  constructor
  · apply (InvImage.wf index wellFounded_lt).mono
    intro a b h
    apply dec.lt_iff_lt.mp
    rw [hi,hi]
    exact h
  intro e
  apply Set.Subsingleton.finite
  intro i p j q
  exact dec.injective ((mono_support (m i) p).trans (mono_support (m j) q).symm)

def logs (x : Surreal.{u}) (n : ℕ) := logValue^[n+1] x

theorem decreasing_logs (p : Large x) : StrictAnti (fun n : ℕ => logValue^[n] x) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [Function.iterate_succ_apply']
  have l := high (logValue (logValue^[n] x)) (Nat.zero_lt_one)
  change logValue (logValue^[n] x) < candidate (logValue (logValue^[n] x)) at l
  rwa [exp_log Compounds.Exponential.onto (down p n).pos] at l

theorem log_sum (p : Atom x) : Summation.Summable (logs x) :=
  decreasing_sum (fun _ _ t => decreasing_logs p.1 (Nat.succ_lt_succ t)) (fun n => p.2 (n+1))

def base (a : Ordinal.{u}) := kappa (-Ordinal.toSurreal a)
def indices (x : Surreal.{u}) := {a : Ordinal.{u} | reach x (base a)}

theorem index_bound (p : Large x) : ∃ b, indices x ⊆ Set.Iic b := by
  obtain ⟨b,q⟩ := coinitial p
  refine ⟨b,?_⟩
  rintro a ⟨n,h⟩
  change a ≤ b
  by_contra! t
  have z := orbit.spaced (neg_lt_neg (Ordinal.toSurreal.strictMono t)) n
  exact q.not_le (h.trans z.le)

theorem index_small (p : Large x) : Small.{u} (indices x) := by
  obtain ⟨b,t⟩ := index_bound p
  haveI := Ordinal.small_Iic b
  exact small_subset t

def blocks (x : Surreal.{u}) (i : (indices x) ×ₗ ℕ) :=
  logs (base (ofLex i).1.val) (ofLex i).2

theorem block_order (x : Surreal.{u}) : StrictAnti (blocks x) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ l
  rcases (Prod.Lex.lt_iff (a,i) (b,j)).mp l with t|⟨t,k⟩
  · have r := separated (neg_lt_neg (Ordinal.toSurreal.strictMono (show a.val < b.val from t))) (i+1)
    exact ((decreasing_logs (orbit.large (-Ordinal.toSurreal b.val))).antitone
      (Nat.zero_le (j+1))).trans_lt r
  change a = b at t
  subst b
  exact decreasing_logs (orbit.large _) (Nat.succ_lt_succ k)

theorem joint_sum (atomic : ∀ a : Ordinal.{u}, Atom (base a)) (x : Surreal.{u}) :
    Summation.Summable (blocks x) := by
  letI : WellFoundedLT ((indices x) ×ₗ ℕ) := ⟨WellFounded.prod_lex (InvImage.wf Subtype.val Ordinal.lt_wf) Nat.lt_wfRel.wf⟩
  exact decreasing_sum (block_order x) (fun i => (atomic (ofLex i).1.val).2 ((ofLex i).2+1))

end Dissertation.Phase2.Paths
