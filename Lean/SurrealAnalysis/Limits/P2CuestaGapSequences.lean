import SurrealAnalysis.Gaps.P2CuestaTypeI

/-! §2.4.3. Ordinal-sequence Cauchy limits. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B025 Dissertation.SurdReview Dissertation.CutReview
variable {G : Sides.{u}} {f : Ordinal.{u} → Surreal.{u}}

def SequenceApproach (f : Ordinal.{u} → Surreal.{u}) (G : Sides.{u}) :=
  ∀ l ∈ G.L, ∀ r ∈ G.R, ∃ i, ∀ j ≥ i, l < f j ∧ f j < r

theorem sequence_pair (g : OrdinaryGap G) : tails f = G ↔ SequenceApproach f G := by
  constructor
  · rintro rfl l ⟨s,v,i,k⟩ r ⟨t,w,j,h⟩
    exact ⟨max i j,fun m b =>
      ⟨v.trans (k _ ((le_max_left _ _).trans b)),(h _ ((le_max_right _ _).trans b)).trans w⟩⟩
  · intro p
    obtain ⟨a,ha⟩ := g.2.2.1
    obtain ⟨b,hb⟩ := g.2.2.2.1
    apply sides_ext
    · intro x
      constructor
      · rintro ⟨s,v,i,k⟩
        apply (g.2.1 x).resolve_right
        intro u
        obtain ⟨j,h⟩ := p a ha x u
        exact (v.trans (k _ (le_max_left i j))).asymm (h _ (le_max_right i j)).2
      · intro u
        obtain ⟨s,h,v⟩ : ∃ s ∈ G.L, x < s := by
          by_contra! bad
          exact g.2.2.2.2.1 ⟨x,u,fun _ t => bad _ t⟩
        obtain ⟨i,k⟩ := p s h b hb
        exact ⟨s,v,i,fun j l => (k j l).1⟩
    · intro x
      constructor
      · rintro ⟨s,v,i,k⟩
        apply (g.2.1 x).resolve_left
        intro u
        obtain ⟨j,h⟩ := p x u b hb
        exact ((k _ (le_max_left i j)).trans v).asymm (h _ (le_max_right i j)).1
      · intro u
        obtain ⟨s,h,v⟩ : ∃ s ∈ G.R, s < x := by
          by_contra! bad
          exact g.2.2.2.2.2 ⟨x,u,fun _ t => bad _ t⟩
        obtain ⟨i,k⟩ := p a ha s h
        exact ⟨s,v,i,fun j l => (k j l).2⟩

theorem tails_narrow (h : Cauchy f) : Narrow (tails f) := by
  intro ε p
  obtain ⟨i,h⟩ := h (ε/8) (by positivity)
  refine ⟨f i - ε/4,⟨f i - ε/8,by linarith,i,fun j b => ?_⟩,
    f i + ε/4,⟨f i + ε/8,by linarith,i,fun j b => ?_⟩,by linarith⟩
  · linarith [(abs_lt.mp (h j b i le_rfl)).1]
  · linarith [(abs_lt.mp (h j b i le_rfl)).2]

theorem tails_ordinary (h : Cauchy f) (k : ¬∃ x, Numerical f x) : OrdinaryGap (tails f) := by
  obtain ⟨a,l,b,r,_⟩ := tails_narrow h 1 zero_lt_one
  refine ⟨tails_sep f,?_,⟨a,l⟩,⟨b,r⟩,?_,?_⟩
  · intro x
    by_contra! bad
    refine k ⟨x,fun ε p => ?_⟩
    obtain ⟨i,v⟩ := h (ε/4) (by positivity)
    have t : |f i-x| < ε/2 := by
      rw [abs_lt]
      constructor
      · by_contra! g
        exact bad.2 ⟨f i+ε/4,by linarith,i,fun j w => by linarith [(abs_lt.mp (v j w i le_rfl)).2]⟩
      · by_contra! g
        exact bad.1 ⟨f i-ε/4,by linarith,i,fun j w => by linarith [(abs_lt.mp (v j w i le_rfl)).1]⟩
    exact ⟨i,fun j w => (abs_sub_le _ (f i) _).trans_lt (by linarith [v j w i le_rfl])⟩
  · rintro ⟨x,⟨s,w,p⟩,g⟩
    obtain ⟨z,t,v⟩ := dense w
    exact t.not_le (g (show z ∈ (tails f).L from ⟨s,v,p⟩))
  · rintro ⟨x,⟨s,w,p⟩,g⟩
    obtain ⟨z,t,v⟩ := dense w
    exact v.not_le (g (show z ∈ (tails f).R from ⟨s,t,p⟩))

theorem sequence_narrow (g : OrdinaryGap G) (k : SequenceApproach f G) (h : Cauchy f) :
    Narrow G := (sequence_pair g).mpr k ▸ tails_narrow h

theorem sequence_typeII (g : OrdinaryGap G) (v : TypeII G) (k : SequenceApproach f G) :
    ¬ Cauchy f := fun h => typeII_not_narrow g v (sequence_narrow g k h)

theorem sequence_typeI (g : OrdinaryGap G) {s : ClassSeries.{u}} (v : s.Represents G)
    (k : SequenceApproach f G) (h : Cauchy f) : s.TendsOff :=
  exponent_limit g (sequence_narrow g k h) v

theorem sequence_converges (h : Cauchy f)
    (k : ¬ ∃ G, OrdinaryGap G ∧ TypeIa G ∧ SequenceApproach f G) : ∃ x, Numerical f x := by
  by_contra bad
  have g := tails_ordinary h bad
  exact k ⟨tails f,g,narrow_typeIa g (tails_narrow h),(sequence_pair g).mp rfl⟩

end Dissertation.Phase2.Cuesta
