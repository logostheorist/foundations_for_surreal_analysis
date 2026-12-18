import SurrealAnalysis.Embeddings.P2CuestaJustification

/-! Small directed unions and transfinite extension of framed game groups. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

namespace Frame
universe v
variable {I : Type v} [Small.{u} I]

theorem unionFrames (f : I → Frame.{u}) [Nonempty I] (d : Directed (· ≤ ·) f) :
    ∃ W : Frame.{u}, (∀ i, f i ≤ W) ∧ ∀ g ∈ W.G, ∃ i, g ∈ (f i).G := by
  let T : Set Game.{u} := ⋃ i, ((f i).G : Set Game)
  have mem : ∀ {g}, g ∈ T ↔ ∃ i, g ∈ (f i).G := Set.mem_iUnion
  have add : ∀ {x y}, x ∈ T → y ∈ T → x+y ∈ T := by
    intro x y hx hy
    obtain ⟨i,hi⟩ := mem.1 hx
    obtain ⟨j,hj⟩ := mem.1 hy
    obtain ⟨k,l,r⟩ := d i j
    exact mem.2 ⟨k,(f k).G.add_mem (inc l hi) (inc r hj)⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have neg : ∀ {x}, x ∈ T → -x ∈ T := by
    intro x hx
    obtain ⟨i,hi⟩ := mem.1 hx
    exact mem.2 ⟨i,(f i).G.neg_mem hi⟩
  let G : AddSubgroup Game.{u} := ⟨⟨⟨T,add⟩,mem.2 ⟨i₀,(f i₀).G.zero_mem⟩⟩,neg⟩
  have : ∀ i, Small.{u} ((f i).G : Set Game) := fun i => (f i).small
  have s : Small.{u} G := show Small.{u} T by unfold T; infer_instance
  let F (k : ℤ) (x : Game.{u}) := ∃ i, (f i).F k x
  have inside : ∀ {k x}, F k x → x ∈ G := fun ⟨i,h⟩ => mem.2 ⟨i,(f i).inside h⟩
  have addF : ∀ {a b x y}, F a x → F b y → F (a+b) (x+y) := by
    rintro _ _ _ _ ⟨i,h⟩ ⟨j,k⟩
    obtain ⟨m,l,r⟩ := d i j
    exact ⟨m,(f m).add (transfer l h) (transfer r k)⟩
  have zero : ∀ {x}, x ∈ G → (F 0 x ↔ 0 ≤ x) := by
    intro x hx
    obtain ⟨i,h⟩ := mem.1 hx
    exact ⟨fun ⟨j,m⟩ => ((f j).zero ((f j).inside m)).1 m,fun k => ⟨i,((f i).zero h).2 k⟩⟩
  refine ⟨⟨G,s,F,inside,addF,zero⟩,?_,fun _ h => mem.1 h⟩
  intro i
  refine ⟨fun _ h => mem.2 ⟨i,h⟩,fun a x h => ⟨?_,fun k => ⟨i,k⟩⟩⟩
  rintro ⟨j,k⟩
  obtain ⟨m,l,r⟩ := d i j
  exact (agree l a h).1 (transfer r k)

theorem upper (U : Frame.{u}) (f : I → Frame.{u}) (h : ∀ i, U ≤ f i)
    (c : ∀ i j, f i ≤ f j ∨ f j ≤ f i) :
    ∃ W : Frame.{u}, U ≤ W ∧ ∀ i, f i ≤ W := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨U,le_rfl,fun i => isEmptyElim i⟩
  | inr e =>
    have d : Directed (· ≤ ·) f := by
      intro i j
      exact (c i j).elim (fun a => ⟨j,a,le_rfl⟩) (fun b => ⟨i,le_rfl,b⟩)
    obtain ⟨W,le,_⟩ := unionFrames f d
    obtain ⟨i⟩ := e
    exact ⟨W,(h i).trans (le i),le⟩

/-- Meet a set of requirements. Record the extension where each requirement
is met, so a later proof may transport the witness into the union. -/
theorem iterate (U : Frame.{u}) (Q : I → Frame.{u} → Prop)
    (step : ∀ i V, U ≤ V → ∃ W, V ≤ W ∧ Q i W) :
    ∃ T : Frame.{u}, U ≤ T ∧ ∀ i, ∃ W, U ≤ W ∧ W ≤ T ∧ Q i W := by
  letI : Nonempty Frame.{u} := ⟨U⟩
  let wf : WellFounded (@WellOrderingRel I) := IsWellFounded.wf
  let P (i : I) (g : ∀ j, WellOrderingRel j i → Frame.{u}) (W : Frame.{u}) :=
    U ≤ W ∧ (∀ j h, g j h ≤ W) ∧ Q i W
  let F i g := Classical.epsilon (P i g)
  let f := wf.fix (C := fun _ => Frame.{u}) F
  have ok (i : I) : P i (fun j _ => f j) (f i) := by
    induction i using wf.induction with
    | h i ih =>
      change P i (fun j _ => f j) (wf.fix F i)
      rw [wf.fix_eq]
      apply Classical.epsilon_spec
      let J := {j // WellOrderingRel j i}
      have total : ∀ j k : J, f j ≤ f k ∨ f k ≤ f j := by
        intro j k
        rcases trichotomous_of WellOrderingRel j.val k.val with h|h|h
        · exact Or.inl ((ih k k.property).2.1 j h)
        · rw [h]
          exact Or.inl le_rfl
        · exact Or.inr ((ih j j.property).2.1 k h)
      obtain ⟨V,hv,s⟩ := upper U (fun j : J => f j) (fun j => (ih j j.property).1) total
      obtain ⟨W,hw,k⟩ := step i V hv
      exact ⟨W,hv.trans hw,fun j h => (s ⟨j,h⟩).trans hw,k⟩
  have total : ∀ i j, f i ≤ f j ∨ f j ≤ f i := by
    intro i j
    rcases trichotomous_of WellOrderingRel i j with h|rfl|h
    · exact Or.inl ((ok j).2.1 i h)
    · exact Or.inl le_rfl
    · exact Or.inr ((ok i).2.1 j h)
  obtain ⟨V,hv,s⟩ := upper U f (fun j => (ok j).1) total
  exact ⟨V,hv,fun i => ⟨f i,(ok i).1,s i,(ok i).2.2⟩⟩

end Frame

end Dissertation.Phase2.Cuesta.Lurie
