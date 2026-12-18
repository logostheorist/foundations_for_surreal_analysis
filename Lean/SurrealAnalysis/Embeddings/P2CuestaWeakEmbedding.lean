import SurrealAnalysis.Embeddings.P2CuestaHereditary

/-! §2.2. Extend a partial order embedding by a single point,
then use Zorn. Graphs keep the domain variable. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

variable {A : Type u} [PartialOrder A]

def Matches (P : Set (A × Game.{u})) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, (p.1 ≤ q.1 ↔ p.2 ≤ q.2)

theorem Matches.single {P : Set (A × Game.{u})} (hp : Matches P)
    {p q : A × Game.{u}} (h : p ∈ P) (k : q ∈ P) (e : p.1 = q.1) : p.2 = q.2 :=
  le_antisymm ((hp p h q k).1 e.le) ((hp q k p h).1 e.ge)

theorem Matches.small {P : Set (A × Game.{u})} (hp : Matches P) : Small.{u} P := by
  apply small_of_injective (f := fun p : P => p.val.1)
  intro p q e
  exact Subtype.ext (Prod.ext e (hp.single p.property q.property e))

theorem Matches.unions {c : Set (Set (A × Game.{u}))}
    (hc : ∀ p ∈ c, Matches p) (hd : IsChain (· ⊆ ·) c) : Matches (⋃₀ c) := by
  intro x hx y hy
  obtain ⟨P,hP,h⟩ := hx
  obtain ⟨Q,hQ,k⟩ := hy
  obtain ⟨R,hR,s,t⟩ := hd.directedOn P hP Q hQ
  exact hc R hR x (s h) y (t k)

theorem Matches.toEmbedding {P : Set (A × Game.{u})} (hp : Matches P)
    (ht : ∀ a, ∃ x, (a,x) ∈ P) :
    ∃ f : A ↪o Game.{u}, ∀ p ∈ P, f p.1 = p.2 := by
  choose f hf using ht
  have he : ∀ a b, f a ≤ f b ↔ a ≤ b := fun a b => (hp _ (hf a) _ (hf b)).symm
  refine ⟨⟨⟨f,?_⟩,he _ _⟩,fun p h => hp.single (hf p.1) h rfl⟩
  exact fun a b h => le_antisymm ((he a b).1 h.le) ((he b a).1 h.ge)

theorem realization {P : Set (A × Game.{u})} (hp : Matches P) (a : A) :
    ∃ x : Game.{u}, ∀ p ∈ P, (a ≤ p.1 ↔ x ≤ p.2) ∧ (p.1 ≤ a ↔ p.2 ≤ x) := by
  have := hp.small
  obtain ⟨S,hS,sub,hs⟩ := enlarge (Prod.snd '' P)
  let L : Set Game.{u} := {x | ∃ p ∈ P, p.1 ≤ a ∧ x ≤ p.2}
  let R : Set Game.{u} := {x | ∃ p ∈ P, a ≤ p.1 ∧ p.2 ≤ x}
  obtain ⟨g,hg⟩ := forms (S := S) L R
  have down : ∀ {x y}, x ∈ S → x ≤ y → y ∈ L → x ∈ L := by
    rintro x y _ h ⟨p,hp',le,k⟩
    exact ⟨p,hp',le,h.trans k⟩
  have up : ∀ {x y}, y ∈ S → x ≤ y → x ∈ R → y ∈ R := by
    rintro x y _ h ⟨p,hp',le,k⟩
    exact ⟨p,hp',le,k.trans h⟩
  have sep : ∀ {x y}, x ∈ L → y ∈ R → x ≤ y := by
    rintro _ _ ⟨p,h,k,l⟩ ⟨q,i,j,m⟩
    exact l.trans (((hp p h q i).1 (k.trans j)).trans m)
  refine ⟨⟦g⟧,fun p h => ?_⟩
  obtain ⟨hi,lo⟩ := hsets hs down up sep hg p.2 (sub ⟨p,h,rfl⟩)
  rw [hi,lo]
  refine ⟨⟨fun k => ⟨p,h,k,le_rfl⟩,?_⟩,⟨fun k => ⟨p,h,k,le_rfl⟩,?_⟩⟩
  · rintro ⟨q,i,j,k⟩
    exact j.trans ((hp q i p h).2 k)
  · rintro ⟨q,i,j,k⟩
    exact ((hp p h q i).2 k).trans j

theorem weak_embedding (S : Set A) (f : S ↪o Game.{u}) :
    ∃ F : A ↪o Game.{u}, ∀ s : S, F s = f s := by
  let P : Set (A × Game.{u}) := Set.range fun x : S => (x.val,f x)
  have hp : Matches P := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact f.le_iff_le.symm
  obtain ⟨M,sub,hm⟩ := zorn_subset_nonempty {p | Matches p}
    (fun c hc hd _ => ⟨⋃₀ c, Matches.unions (fun _ h => hc h) hd,fun _ h => Set.subset_sUnion_of_mem h⟩) P hp
  have h : Matches M := hm.1
  have total : ∀ a, ∃ x, (a,x) ∈ M := by
    intro a
    obtain ⟨x,hx⟩ := realization h a
    have k : Matches (insert (a,x) M) := by
      rintro p (rfl|i) q (rfl|j)
      · exact iff_of_true le_rfl le_rfl
      · exact (hx q j).1
      · exact (hx p i).2
      · exact h p i q j
    exact ⟨x,hm.2 k (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  obtain ⟨F,hF⟩ := h.toEmbedding total
  exact ⟨F,fun s => hF _ (sub ⟨s,rfl⟩)⟩

end Dissertation.Phase2.Cuesta.Lurie
