import SurrealAnalysis.Preimages.P2Selected

/-! Named scalars in a model of the field tables and term occurrence
in the true fragment of a fixed structure. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Selection
open FirstOrder FirstOrder.Language

section Tables
variable {Q K : Type*} [LinearOrderedField Q] [LinearOrderedField K]

structure Tables (c : Q → K) : Prop where
  zero : c 0 = 0
  one : c 1 = 1
  add : ∀ a b, c (a+b) = c a + c b
  mul : ∀ a b, c (a*b) = c a * c b
  lt : StrictMono c

variable {c : Q → K} (h : Tables c)
def embedding (h : Tables c) : Q →+*o K :=
  ⟨⟨⟨⟨c,h.one⟩,h.mul⟩,h.zero,h.add⟩,h.lt.monotone⟩

include h in
theorem scalars : Function.Injective c ∧
    ∃ _ : Module Q K, (∀ q : Q, ∀ x : K, q • x = c q * x) ∧
      (∀ q : Q, 0 < q → StrictMono (fun x : K => q • x)) ∧
      (∀ x : K, 0 < x → StrictMono (fun q : Q => q • x)) := by
  refine ⟨h.lt.injective,Module.compHom K (embedding h).toRingHom,fun _ _ => rfl,?_,?_⟩
  · exact fun q p _ _ l => mul_lt_mul_of_pos_left l (h.zero.symm.trans_lt (h.lt p))
  · exact fun x p _ _ l => mul_lt_mul_of_pos_right (h.lt l) p
end Tables

variable {L : Language.{v,w}} (A : Type*) [L.Structure A] {n : ℕ}

def graphBlock (t : L.Term (Fin n)) : Matrix L :=
  ⟨n,1,Term.equal (.var (.inr 0)) (t.relabel Sum.inl)⟩

theorem occurs (t : L.Term (Fin n)) : sentence (graphBlock t) ∈ trueFragment L A := by
  refine ⟨⟨_,(BoundedFormula.IsAtomic.equal _ _).isQF,rfl⟩,(sentence_iff _).mpr ?_⟩
  intro x
  refine ⟨fun _ => t.realize x,?_⟩
  simp [Sat,graphBlock,Formula.realize_equal,Term.realize_relabel,Function.comp_def]

def occurring (L : Language.{v,w}) (n : ℕ) (A : Type*) [L.Structure A] :=
  {t : L.Term (Fin n) | ∃ φ : L.Formula (Fin n ⊕ Fin 1),
    φ = Term.equal (.var (.inr 0)) (t.relabel Sum.inl) ∧
    sentence ⟨n,1,φ⟩ ∈ trueFragment L A}

theorem exhaust : occurring L n A = Set.univ := by
  exact Set.eq_univ_of_forall fun t => ⟨_,rfl,occurs A t⟩

theorem rank_sup (rank : L.Term (Fin n) → Ordinal.{u}) :
    sSup (rank '' occurring L n A) = sSup (Set.range rank) := by
  rw [exhaust,Set.image_univ]

end Dissertation.Phase2.Witness.Selection
