import SurrealAnalysis.Gaps.P2CuestaLimits

/-! Analytic completion and the optional two external endpoints. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.SurdReview
open Dissertation.B025

def setCuts : Set Sides.{u} :=
  {A | Separated A ∧ Small.{u} A.L ∧ Small.{u} A.R}

def classCuts : Set Sides.{u} := {A | Separated A}

def extendedValues (X : Set Sides.{u}) : Set Result.{u} :=
  {v | ∃ A ∈ X, ∃ s : Separated A, N A s = v}

theorem all_values : extendedValues (classCuts.{u} \ setCuts) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨A,s,h,e⟩ := extended_image v
  exact ⟨A,⟨s,fun p => h p.2⟩,s,e⟩

def off : Sides.{u} := ⟨∅, Set.univ⟩
def onCut : Sides.{u} := ⟨Set.univ, ∅⟩

def AnalyticValue : Result.{u} → Prop
  | .num _ => True
  | .boundary A _ _ => OrdinaryGap A

def ExtendedAnalytic (v : Result.{u}) : Prop :=
  AnalyticValue v ∨ reprSide v = off ∨ reprSide v = onCut

theorem projected (v : Result.{u}) : ExtendedAnalytic (analytic v) := by
  cases v with
  | num _ => exact .inl trivial
  | boundary A s e =>
    by_cases h : ∃ x, CutPoint A x
    · rw [collapse s e h.choose_spec]
      exact .inl trivial
    rw [analytic,dif_neg h]
    by_cases l : A.L.Nonempty
    · by_cases r : A.R.Nonempty
      · exact .inl ⟨s,e,l,r,fun ⟨x,p⟩ => h ⟨x,.inl p⟩,fun ⟨x,p⟩ => h ⟨x,.inr p⟩⟩
      · exact .inr (.inr (sides_ext
          (fun x => ⟨fun _ => trivial, fun _ => (e x).resolve_right (fun hx => r ⟨x,hx⟩)⟩)
          (fun x => ⟨fun hx => (r ⟨x,hx⟩).elim,fun hx => False.elim hx⟩)))
    · exact .inr (.inl (sides_ext
        (fun x => ⟨fun hx => (l ⟨x,hx⟩).elim,fun hx => False.elim hx⟩)
        (fun x => ⟨fun _ => trivial, fun _ => (e x).resolve_left (fun hx => l ⟨x,hx⟩)⟩)))

theorem projected_range : Set.range (analytic.{u}) = {v | ExtendedAnalytic v} := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact projected w
  · intro h
    refine ⟨v,?_⟩
    cases v with
    | num _ => rfl
    | boundary A s e =>
      have none : ¬ ∃ x, CutPoint A x := by
        rintro ⟨x,p⟩
        rcases h with g|l|r
        · change OrdinaryGap A at g
          exact p.elim (fun k => g.2.2.2.2.1 ⟨x,k⟩) (fun k => g.2.2.2.2.2 ⟨x,k⟩)
        · change A = off at l
          rw [l] at p
          exact p.elim (fun k => False.elim k.1)
            (fun k => (sub_lt_self x zero_lt_one).not_le (k.2 (show x-1 ∈ off.R from trivial)))
        · change A = onCut at r
          rw [r] at p
          exact p.elim
            (fun k => (lt_add_of_pos_right x zero_lt_one).not_le (k.2 (show x+1 ∈ onCut.L from trivial)))
            (fun k => False.elim k.1)
      rw [analytic,dif_neg none]

end Dissertation.Phase2.Cuesta
