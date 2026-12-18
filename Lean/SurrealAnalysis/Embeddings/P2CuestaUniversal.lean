import SurrealAnalysis.Embeddings.P2CuestaFrameValue
import SurrealAnalysis.Embeddings.P2CuestaWeakEmbedding

/-! §2.2. Lurie's universal embedding theorem. The group extension
is additive and preserves and reflects the partial order. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

variable {A : Type u} [OrderedAddCommGroup A] {P : Set (A × Game.{u})}

structure GroupGraph (P : Set (A × Game.{u})) : Prop where
  order : Matches P
  zero : (0,0) ∈ P
  add : ∀ {a b x y}, (a,x) ∈ P → (b,y) ∈ P → (a+b,x+y) ∈ P
  neg : ∀ {a x}, (a,x) ∈ P → (-a,-x) ∈ P

namespace GroupGraph
theorem unions {c : Set (Set (A × Game.{u}))}
    (hc : ∀ p ∈ c, GroupGraph p) (hd : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
    GroupGraph (⋃₀ c) := by
  obtain ⟨M,hm⟩ := ne
  refine ⟨Matches.unions (fun p h => (hc p h).order) hd,⟨M,hm,(hc M hm).zero⟩,?_,?_⟩
  · intro a b x y h k
    obtain ⟨R,i,h⟩ := h
    obtain ⟨S,j,k⟩ := k
    obtain ⟨T,m,l,r⟩ := hd.directedOn R i S j
    exact ⟨T,m,(hc T m).add (l h) (r k)⟩
  · rintro a x ⟨R,i,h⟩
    exact ⟨R,i,(hc R i).neg h⟩

theorem subgroup (h : GroupGraph P) :
    ∃ G : AddSubgroup Game.{u}, (G : Set Game) = Prod.snd '' P := by
  let S := Prod.snd '' P
  have add : ∀ {x y}, x ∈ S → y ∈ S → x+y ∈ S := by
    rintro _ _ ⟨⟨a,x⟩,i,rfl⟩ ⟨⟨b,y⟩,j,rfl⟩
    exact ⟨_,h.add i j,rfl⟩
  have neg : ∀ {x}, x ∈ S → -x ∈ S := by
    rintro _ ⟨⟨a,x⟩,i,rfl⟩
    exact ⟨_,h.neg i,rfl⟩
  exact ⟨⟨⟨⟨S,add⟩,⟨_,h.zero,rfl⟩⟩,neg⟩,rfl⟩

theorem single (h : GroupGraph P) (a : A) :
    ∃ x : Game.{u}, ∀ n : ℤ, ∀ t y, (t,y) ∈ P → (n • a ≤ t ↔ n • x ≤ y) := by
  obtain ⟨G,e⟩ := subgroup h
  have := h.order.small
  have s : Small.{u} G := by
    change Small.{u} (G : Set Game)
    rw [e]
    infer_instance
  let F (n : ℤ) (y : Game.{u}) := ∃ t, (t,y) ∈ P ∧ n • a ≤ t
  have mem : ∀ {t y}, (t,y) ∈ P → y ∈ G := fun {t y} m =>
    show y ∈ (G : Set Game) by rw [e]; exact ⟨_,m,rfl⟩
  have inside : ∀ {n y}, F n y → y ∈ G := fun ⟨_,m,_⟩ => mem m
  have add : ∀ {n k y z}, F n y → F k z → F (n+k) (y+z) := by
    rintro n k y z ⟨t,m,l⟩ ⟨b,i,j⟩
    exact ⟨t+b,h.add m i,by rw [add_zsmul]; exact add_le_add l j⟩
  have zero : ∀ {y}, y ∈ G → (F 0 y ↔ 0 ≤ y) := by
    intro y hy
    change y ∈ (G : Set Game) at hy
    rw [e] at hy
    constructor
    · rintro ⟨t,m,l⟩
      rw [zero_zsmul] at l
      exact (h.order _ h.zero _ m).1 l
    · intro l
      obtain ⟨⟨t,z⟩,m,rfl⟩ := hy
      exact ⟨t,m,by rw [zero_zsmul]; exact (h.order _ h.zero _ m).2 l⟩
  let U : Frame.{u} := ⟨G,s,F,inside,add,zero⟩
  obtain ⟨x,k⟩ := U.realize
  refine ⟨x,fun n t y m => ?_⟩
  rw [← k n y (mem m)]
  refine ⟨fun l => ⟨t,m,l⟩,?_⟩
  rintro ⟨b,i,j⟩
  exact j.trans ((h.order _ i _ m).2 le_rfl)

theorem shift {B : Type*} [OrderedAddCommGroup B] {a t b : B} {n k : ℤ} :
    t + n • a ≤ b + k • a ↔ (n-k) • a ≤ b-t := by
  rw [sub_zsmul,← sub_eq_add_neg,sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le']

theorem extend (h : GroupGraph P) (a : A) :
    ∃ M, GroupGraph M ∧ P ⊆ M ∧ ∃ x, (a,x) ∈ M := by
  obtain ⟨x,cmp⟩ := h.single a
  let M : Set (A × Game.{u}) :=
    {q | ∃ t y, (t,y) ∈ P ∧ ∃ n : ℤ, (t+n•a,y+n•x) = q}
  have sub : P ⊆ M := by
    rintro ⟨t,y⟩ m
    exact ⟨t,y,m,0,by simp⟩
  refine ⟨M,⟨?_,sub h.zero,?_,?_⟩,sub,x,0,0,h.zero,1,by simp⟩
  · rintro _ ⟨t,y,i,n,rfl⟩ _ ⟨b,z,j,k,rfl⟩
    simp only [shift]
    exact cmp (n-k) _ _ (by simpa only [sub_eq_add_neg] using h.add j (h.neg i))
  · rintro _ _ _ _ ⟨t,y,i,n,e⟩ ⟨b,z,j,k,r⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    exact ⟨t+b,y+z,h.add i j,n+k,by simp only [add_zsmul,add_add_add_comm]⟩
  · rintro _ _ ⟨t,y,i,n,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨-t,-y,h.neg i,-n,by simp [neg_add,add_comm]⟩

end GroupGraph

/-- Theorem universallyembeddinggroup. The ambient inclusion has induced
operations and order, and the original embedding reflects order. -/
theorem universal_embedding (S : AddSubgroup A) (f : S →+ Game.{u})
    (hf : ∀ p q, f p ≤ f q ↔ p ≤ q) :
    ∃ F : A →+ Game.{u}, (∀ a b, F a ≤ F b ↔ a ≤ b) ∧ ∀ s : S, F s = f s := by
  let P := Set.range fun s : S => (s.val,f s)
  have hp : GroupGraph P := by
    refine ⟨?_,⟨0,by simp⟩,?_,?_⟩
    · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
      exact (hf s t).symm
    · rintro _ _ _ _ ⟨s,e⟩ ⟨t,r⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      exact ⟨s+t,by simp⟩
    · rintro _ _ ⟨s,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨-s,by simp⟩
  obtain ⟨M,sub,hm⟩ := zorn_subset_nonempty {p | GroupGraph p}
    (fun c hc hd ne => ⟨⋃₀ c,GroupGraph.unions (fun _ h => hc h) hd ne,
      fun _ h => Set.subset_sUnion_of_mem h⟩) P hp
  have h : GroupGraph M := hm.1
  have total : ∀ a, ∃ x, (a,x) ∈ M := by
    intro a
    obtain ⟨N,i,j,x,k⟩ := h.extend a
    exact ⟨x,hm.2 i j k⟩
  obtain ⟨F,k⟩ := h.order.toEmbedding total
  have add : ∀ a b, F (a+b) = F a + F b := by
    intro a b
    obtain ⟨x,i⟩ := total a
    obtain ⟨y,j⟩ := total b
    exact (k _ (h.add i j)).trans (congrArg₂ (·+·) (k _ i) (k _ j)).symm
  exact ⟨AddMonoidHom.mk' F add,fun _ _ => F.le_iff_le,fun s => k _ (sub ⟨s,rfl⟩)⟩

theorem universal_group (A : Type u) [OrderedAddCommGroup A] :
    ∃ F : A →+ Game.{u}, ∀ a b, F a ≤ F b ↔ a ≤ b := by
  have h : ∀ p q : (⊥ : AddSubgroup A), (0 : (⊥ : AddSubgroup A) →+ Game.{u}) p ≤ (0 : (⊥ : AddSubgroup A) →+ Game.{u}) q ↔ p ≤ q :=
    fun p q => iff_of_true le_rfl (Subsingleton.elim p q).le
  obtain ⟨F,hF,_⟩ := universal_embedding _ _ h
  exact ⟨F,hF⟩

end Dissertation.Phase2.Cuesta.Lurie
