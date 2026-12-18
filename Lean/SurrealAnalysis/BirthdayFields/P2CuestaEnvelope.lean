import SurrealAnalysis.BirthdayFields.P2CuestaNormalize

/-! A common multiplicatively closed support, inside the epsilon field,
for finitely many finite elements. -/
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

theorem finite_union_support (h : omega0 ^ D = D) {s : Finset ℕ} {f : ℕ → Surreal.{u}}
    (m : ∀ i ∈ s, f i ∈ Facts.epsilonField h) :
    ∃ y ∈ Facts.epsilonField h, ∀ i ∈ s, active (f i) ⊆ active y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,(Facts.epsilonField h).zero_mem,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨y,k,v⟩ := ih (fun j b => m _ (Finset.mem_insert_of_mem b))
    obtain ⟨z,r,t⟩ := positive_union h k (m i (Finset.mem_insert_self _ _)) Set.Subset.rfl Set.Subset.rfl
    refine ⟨z,r,?_⟩
    rw [t]
    intro j b d a
    rcases Finset.mem_insert.1 b with e|u
    · subst j; exact Or.inr a
    exact Or.inl (v j u a)

theorem finite_support (k : ind x ≤ 0) (a : d ∈ active x) : d.val ≤ 1 := by
  by_contra! b
  have p := power_lt.2 (show unitScale.val < d.val from unit_val.trans_lt b)
  have z : power (unitScale.{u}) = 0 := (onto _).choose_spec
  rw [z] at p
  exact p.not_le ((active_index a).2.trans k)

theorem monoid_support (h : omega0 ^ D = D) {s : Finset ℕ} {f : ℕ → Surreal.{u}}
    (m : ∀ i ∈ s, f i ∈ Facts.epsilonField h) (bound : ∀ i ∈ s, ind (f i) ≤ 0) :
    ∃ w ∈ Facts.epsilonField h, SupportMonoid w ∧ ∀ i ∈ s, active (f i) ⊆ active w := by
  obtain ⟨y,t,k⟩ := finite_union_support h m
  let U := {d ∈ active y | d.val < 1}
  obtain ⟨g,mg,a,l⟩ := support_indicator h t (show U ⊆ active y from fun _ c => c.1)
  have pos : PositiveCoeffs g := fun d b => lt_of_le_of_ne (l d) (d.nonzero_iff.2 b).symm
  have sm : BelowUnit g := fun d b => (show d ∈ U from a ▸ b).2
  have w := geometric_identity sm
  obtain ⟨r,v⟩ := geometric_monoid pos sm w
  let E := Facts.epsilonField h
  refine ⟨_,E.inv_mem (E.sub_mem E.one_mem mg),r,?_⟩
  intro i b d u
  rcases (finite_support (bound _ b) u).eq_or_lt with e|e
  · exact r.unit ((one_active _).2 e)
  apply v
  rw [a]
  exact ⟨k i b u,e⟩

variable {w : Surreal.{u}}

theorem SupportMonoid.mul (h : SupportMonoid w) (a : active x ⊆ active w)
    (b : active y ⊆ active w) : active (x*y) ⊆ active w := by
  intro d k
  obtain ⟨e,l,f,r,t⟩ := product_support k
  have eq : scaleProduct e f = d := Scale.ext_val t
  rw [← eq]
  exact h.product _ (a l) _ (b r)

theorem SupportMonoid.pow (h : SupportMonoid w) (a : active x ⊆ active w) (n : ℕ) :
    active (x^n) ⊆ active w := by
  induction n with
  | zero => rw [pow_zero];exact h.unit
  | succ n ih => rw [pow_succ];exact h.mul ih a

theorem support_sum {s : Finset ℕ} {f : ℕ → Surreal.{u}}
    (a : ∀ i ∈ s, active (f i) ⊆ active w) : active (∑ i ∈ s, f i) ⊆ active w := by
  apply Finset.sum_induction f (fun x => active x ⊆ active w) _ _ a
  · exact fun _ _ b k => (active_add _ _).trans (Set.union_subset b k)
  · exact fun _ k => ((active_index k).1 rfl).elim

theorem SupportMonoid.normalized (h : SupportMonoid w)
    (m : ∀ i ∈ (taylor (e.weak.trunc x) q).support, active (normCoeff q x e i) ⊆ active w)
    (b : active ((y-e.weak.trunc x)/e.val) ⊆ active w) :
    active (q.eval y / q.eval (e.weak.trunc x)) ⊆ active w := by
  rw [norm_eval q x y e]
  exact support_sum (fun i a => h.mul (m _ a) (h.pow b _))

end Dissertation.Phase2.Cuesta.Ehrlich
