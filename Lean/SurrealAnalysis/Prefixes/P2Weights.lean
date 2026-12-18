import SurrealAnalysis.Prefixes.P2ProductPrefixes

/-! Addendum 16. The day count is the inherited order type. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}

def dayOrder (c : Ordinal.{u}) (p : Days.{u}) :
    {i // i < c ∧ p i} ≃o {j // j < mass c p} := by
  let f : {i // i < c ∧ p i} → {j // j < mass c p} :=
    fun i => ⟨(B047.part c p).before i, (B047.part c p).inside _ i.2⟩
  refine StrictMono.orderIsoOfSurjective f ?_ ?_
  · exact fun i j l => (B047.part c p).step _ _ i.2 l
  rintro ⟨j,h⟩
  obtain ⟨i,m,r⟩ := (B047.part c p).full j h
  exact ⟨⟨i,m⟩, Subtype.ext r⟩

theorem finite_union {ι : Type*} (c : Ordinal.{u}) (p : ι → Days.{u})
    (s : Finset ι) (a : Ordinal.{u}) (h : ∀ i ∈ s, weight c (p i) ≤ a) :
    weight c (fun j => ∃ i ∈ s, p i j) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [nullmass _ _ (by simp)]
    exact Ordinal.zero_le _
  | @insert i s _ ih =>
    refine le_trans (wmerge (q := p i) (r := fun j => ∃ k ∈ s, p k j) ?_)
      (max_le (h i (Finset.mem_insert_self _ _)) (ih (fun k hk => h k (Finset.mem_insert_of_mem hk))))
    rintro j _ ⟨k,hk,v⟩
    rcases Finset.mem_insert.mp hk with rfl|m
    · exact Or.inl v
    exact Or.inr ⟨_,m,v⟩

theorem infinite_union :
    (∀ i : Ordinal.{u}, weight omega0 (fun j => j = i) ≤ 1) ∧
    weight omega0 (fun j => ∃ i : Ordinal.{u}, j = i) = omega0 := by
  constructor
  · intro i
    apply le_trans (leading_le_self _)
    refine ranked (f := fun _ => 0) (fun _ _ _ => zero_lt_one) ?_
    rintro _ _ lt _ rfl rfl
    exact (lt_irrefl _ lt).elim
  simp only [weight,exists_eq', mass_all]
  simpa using leading_power (1:Ordinal.{u})

end Dissertation.Phase2.PureLengths
