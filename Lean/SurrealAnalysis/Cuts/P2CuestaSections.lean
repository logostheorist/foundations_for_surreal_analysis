import SurrealAnalysis.Fields.P2CuestaOrder
import SurrealAnalysis.Cuts.Consequences
import SurrealAnalysis.Games.UpInfinitesimal

/-! Sections of quotient games and cuts in an arbitrary linear order.
No density, endpoints or totality on games are assumed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open SetTheory Dissertation.B060 Dissertation.B025 Dissertation.SurdReview
open Surreal (toGame)

def leftSection (G : Game.{u}) : Cut Surreal.{u} where
  L := {x | Game.LF (toGame x) G}
  R := {x | G ≤ toGame x}
  cover x := (em (G ≤ toGame x)).symm.imp_left Game.not_le.mp
  sep := by
    intro x y hx hy
    exact lt_of_not_ge fun h => Game.not_le.mpr hx
      (le_trans hy ((toGame_le_iff y x).mpr h))

def rightSection (G : Game.{u}) : Cut Surreal.{u} where
  L := {x | toGame x ≤ G}
  R := {x | Game.LF G (toGame x)}
  cover x := (em (toGame x ≤ G)).imp_right Game.not_le.mp
  sep := by
    intro x y hx hy
    exact lt_of_not_ge fun h => Game.not_le.mpr hy
      (le_trans ((toGame_le_iff y x).mpr h) hx)

def banks (c : Cut Surreal.{u}) : Sides.{u} := ⟨c.L,c.R⟩

theorem numeric_sections (a : Surreal.{u}) :
    banks (leftSection (toGame a)) = upperBank a ∧
    banks (rightSection (toGame a)) = lowerBank a := by
  simp only [banks,leftSection,rightSection,upperBank,lowerBank,← Game.not_le,
    toGame_le_iff,not_le,and_self]

theorem up_sections :
    leftSection Dissertation.B004.up.{u} = rightSection (toGame 0) ∧
    rightSection Dissertation.B004.up.{u} = rightSection (toGame 0) := by
  obtain ⟨hp,h⟩ := Dissertation.B004.up_infinitesimal.{u}
  have le (x : Surreal.{u}) (hx : x ≤ 0) : toGame x < Dissertation.B004.up :=
    lt_of_le_of_lt ((toGame_le_iff x 0).mpr hx) hp
  constructor
  · apply Cut.ext
    ext x
    change Game.LF (toGame x) _ ↔ toGame x ≤ toGame 0
    rw [← Game.not_le,toGame_le_iff]
    exact ⟨fun k => le_of_not_gt fun t => k (h x t).le,fun k => (le x k).not_le⟩
  apply Cut.ext
  ext x
  change toGame x ≤ _ ↔ toGame x ≤ toGame 0
  rw [toGame_le_iff]
  exact ⟨fun k => le_of_not_gt fun t => (h x t).not_le k,fun k => (le x k).le⟩

variable {X : Type u} [LinearOrder X]

def ConwayPair (L R : Set X) := ∀ x ∈ L, ∀ y ∈ R, x < y

theorem cuesta_iff (L R : Set X) :
    (∃ c : Cut X, c.L = L ∧ c.R = R) ↔ ConwayPair L R ∧ L ∪ R = Set.univ := by
  constructor
  · rintro ⟨c,rfl,rfl⟩
    exact ⟨fun _ a _ b => c.sep a b,c.exhaustive⟩
  rintro ⟨s,h⟩
  exact ⟨⟨L,R,fun x => show x ∈ L ∪ R by rw [h]; trivial,fun a b => s _ a _ b⟩,rfl,rfl⟩

namespace Cut
variable (c : Cut X)

def Dedekind := c.L.Nonempty ∧ c.R.Nonempty
def Point (x : X) := IsGreatest c.L x ∨ IsLeast c.R x
def Rational := c.Dedekind ∧ ∃ x, c.Point x
def Gap := c.Dedekind ∧ (¬ ∃ x, IsGreatest c.L x) ∧ ¬ ∃ x, IsLeast c.R x

theorem gap_iff : c.Gap ↔ c.Dedekind ∧ ¬ c.Rational := by
  simp only [Gap,Rational,Point,exists_or]
  tauto

theorem classify (h : c.Dedekind) : c.Rational ∨ c.Gap := by
  rw [gap_iff]
  exact (em c.Rational).imp_right (And.intro h)

theorem adjacent : (after false).Point false ∧ (after false).Point true := by
  constructor
  · exact .inl ⟨show false ≤ false from le_rfl,fun _ h => h⟩
  · exact .inr ⟨show false < true by decide,by
      intro y
      change false < y → true ≤ y
      cases y <;> decide⟩

end Cut
end Dissertation.Phase2.Cuesta
