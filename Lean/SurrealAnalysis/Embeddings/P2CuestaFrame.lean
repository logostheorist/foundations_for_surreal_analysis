import SurrealAnalysis.Embeddings.P2CuestaAcceleration
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-! §2.2. A set-sized subgroup, its framing and the extension relation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

theorem subgroup_cover (S : Set Game.{u}) [Small.{u} S] :
    ∃ G : AddSubgroup Game.{u}, Small.{u} G ∧ S ⊆ G := by
  let f (p : Bool × Shrink.{u} S) :=
    if p.1 then ((equivShrink S).symm p.2).val else -((equivShrink S).symm p.2).val
  let T := Set.range fun l : List (Bool × Shrink.{u} S) => (l.map f).sum
  have add : ∀ {x y}, x ∈ T → y ∈ T → x+y ∈ T := by
    rintro _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨l++m,by simp⟩
  have neg : ∀ {x}, x ∈ T → -x ∈ T := by
    rintro _ ⟨l,rfl⟩
    refine ⟨l.map (fun p => (!p.1,p.2)),?_⟩
    simp only [List.sum_neg,List.map_map]
    congr 2
    funext p
    rcases p with ⟨b,s⟩
    cases b <;> simp [f]
  let G : AddSubgroup Game.{u} := ⟨⟨⟨T,add⟩,⟨[],rfl⟩⟩,neg⟩
  refine ⟨G,show Small.{u} T by unfold T; infer_instance,?_⟩
  intro x hx
  exact ⟨[(true,equivShrink S ⟨x,hx⟩)],by simp [f]⟩

structure Frame where
  G : AddSubgroup Game.{u}
  small : Small.{u} G
  F : ℤ → Game.{u} → Prop
  inside : ∀ {i x}, F i x → x ∈ G
  add : ∀ {i j x y}, F i x → F j y → F (i+j) (x+y)
  zero : ∀ {x}, x ∈ G → (F 0 x ↔ 0 ≤ x)

namespace Frame
attribute [instance] small

variable {U V W : Frame.{u}}

instance : LE Frame where
  le U V := U.G ≤ V.G ∧ ∀ k x, x ∈ U.G → (V.F k x ↔ U.F k x)

theorem inc (h : U ≤ V) : U.G ≤ V.G := h.1
theorem agree (h : U ≤ V) (k) {x} (hx : x ∈ U.G) : V.F k x ↔ U.F k x := h.2 k x hx
theorem transfer (h : U ≤ V) {k x} (hx : U.F k x) : V.F k x :=
  (agree h k (U.inside hx)).2 hx

instance : Preorder Frame where
  le_refl _ := ⟨le_rfl,fun _ _ _ => Iff.rfl⟩
  le_trans _ _ _ h k := ⟨(inc h).trans (inc k), fun i x hx =>
    (agree k i (inc h hx)).trans (agree h i hx)⟩

theorem upward {n x y} (h : U.F n x) (hy : y ∈ U.G) (le : x ≤ y) : U.F n y := by
  have k := U.add ((U.zero (U.G.sub_mem hy (U.inside h))).2 (sub_nonneg.2 le)) h
  simpa using k

def flip (U : Frame.{u}) : Frame.{u} where
  G := U.G
  small := U.small
  F i := U.F (-i)
  inside := U.inside
  add h k := by simp only [neg_add]; exact U.add h k
  zero h := by simp only [neg_zero]; exact U.zero h

@[simp] theorem flip_flip (U : Frame.{u}) : U.flip.flip = U := by
  unfold flip
  simp

theorem flip_mono (h : U ≤ V) : U.flip ≤ V.flip :=
  ⟨h.1,fun i x hx => h.2 (-i) x hx⟩

def JustifiedAt (U : Frame.{u}) (n : ℤ) (g : Game.{u}) : Prop :=
  ∃ x, U.F (-1) x ∧ ¬ U.F (n-1) (g+x)

def Justified (U : Frame.{u}) : Prop :=
  ∀ (n : ℤ), 1 < n → ∀ g ∈ U.G,
    (¬ U.F n g → U.JustifiedAt n g) ∧ (¬ U.flip.F n g → U.flip.JustifiedAt n g)

theorem Justified.flip (h : U.Justified) : U.flip.Justified := by
  intro n hn g hg
  rw [flip_flip]
  exact (h n hn g hg).symm

theorem JustifiedAt.mono (h : U ≤ V) {n g} (hg : g ∈ U.G)
    (j : U.JustifiedAt n g) : V.JustifiedAt n g := by
  obtain ⟨x,hx,k⟩ := j
  exact ⟨x,transfer h hx,mt (agree h _ (U.G.add_mem hg (U.inside hx))).1 k⟩

/-- Enlarge the underlying subgroup by taking upward closures. -/
def enlargeTo (U : Frame.{u}) (G : AddSubgroup Game.{u}) [Small.{u} G] :
    Frame.{u} where
  G := G
  small := inferInstance
  F i x := x ∈ G ∧ ∃ y, U.F i y ∧ y ≤ x
  inside h := h.1
  add := by
    rintro i j x y ⟨hx,a,ha,la⟩ ⟨hy,b,hb,lb⟩
    exact ⟨G.add_mem hx hy,a+b,U.add ha hb,add_le_add la lb⟩
  zero := by
    intro x hx
    constructor
    · rintro ⟨_,y,m,k⟩
      exact ((U.zero (U.inside m)).1 m).trans k
    · exact fun h => ⟨hx,0,(U.zero U.G.zero_mem).2 le_rfl,h⟩

theorem grow (U : Frame.{u}) (T : Set Game.{u}) [Small.{u} T] :
    ∃ V : Frame.{u}, U ≤ V ∧ T ⊆ V.G := by
  have : Small.{u} (U.G : Set Game) := U.small
  obtain ⟨G,s,h⟩ := subgroup_cover ((U.G : Set Game) ∪ T)
  refine ⟨U.enlargeTo G,⟨fun _ hx => h (Or.inl hx),?_⟩,fun _ hx => h (Or.inr hx)⟩
  intro i x hx
  exact ⟨fun ⟨_,_,k,l⟩ => upward k hx l,fun k => ⟨h (Or.inl hx),x,k,le_rfl⟩⟩

end Frame

end Dissertation.Phase2.Cuesta.Lurie
