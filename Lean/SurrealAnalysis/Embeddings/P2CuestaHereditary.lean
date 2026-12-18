import SurrealAnalysis.Games.P2GameCodes

/-! §2.2. Hereditary sets and Lurie's comparison lemma. Use a witness form
at each value because two equivalent games can have different options. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

def Hereditary (S : Set Game.{u}) : Prop :=
  ∀ x ∈ S, ∃ g : PGame.{u}, (⟦g⟧ : Game) = x ∧
    (∀ i, (⟦g.moveLeft i⟧ : Game) ∈ S) ∧ (∀ i, (⟦g.moveRight i⟧ : Game) ∈ S)

theorem hereditary_stage (α : Ordinal.{u}) : Hereditary (ValueStage α) := by
  rintro _ ⟨g,h,rfl⟩
  exact ⟨g,rfl,fun i => ⟨_,(PGame.birthday_moveLeft_lt i).le.trans h,rfl⟩,
    fun i => ⟨_,(PGame.birthday_moveRight_lt i).le.trans h,rfl⟩⟩

theorem enlarge (S : Set Game.{u}) [Small.{u} S] :
    ∃ T : Set Game.{u}, Small.{u} T ∧ S ⊆ T ∧ Hereditary T := by
  obtain ⟨α,h⟩ := Ordinal.bddAbove_of_small (Game.birthday '' S)
  exact ⟨ValueStage α, small_value_stage α, fun x hx =>
    (valueStage_iff _ _).2 (h ⟨x,hx,rfl⟩), hereditary_stage α⟩

theorem options_le {g h : PGame.{u}} :
    (⟦g⟧ : Game) ≤ ⟦h⟧ ↔
      (∀ i, ¬ (⟦h⟧ : Game) ≤ ⟦g.moveLeft i⟧) ∧
      (∀ i, ¬ (⟦h.moveRight i⟧ : Game) ≤ ⟦g⟧) := by
  simp only [← PGame.le_iff_game_le, PGame.not_le]
  exact PGame.le_iff_forall_lf

theorem left_not_ge (g : PGame.{u}) (i) : ¬ (⟦g⟧ : Game) ≤ ⟦g.moveLeft i⟧ :=
  (options_le.1 le_rfl).1 i

theorem right_not_le (g : PGame.{u}) (i) : ¬ (⟦g.moveRight i⟧ : Game) ≤ ⟦g⟧ :=
  (options_le.1 le_rfl).2 i

def HasOptions (g : PGame.{u}) (L R : Set Game.{u}) : Prop :=
  (∀ v, v ∈ L ↔ ∃ i, (⟦g.moveLeft i⟧ : Game) = v) ∧
  (∀ v, v ∈ R ↔ ∃ i, (⟦g.moveRight i⟧ : Game) = v)

/-- The comparison works for any form with exactly these option values. -/
theorem hsets {S L R : Set Game.{u}} (hs : Hereditary S)
    (down : ∀ {x y}, x ∈ S → x ≤ y → y ∈ L → x ∈ L)
    (up : ∀ {x y}, y ∈ S → x ≤ y → x ∈ R → y ∈ R)
    (sep : ∀ {x y}, x ∈ L → y ∈ R → x ≤ y)
    {g : PGame.{u}} (hg : HasOptions g (S \ R) (S \ L)) :
    ∀ x ∈ S, ((⟦g⟧ : Game) ≤ x ↔ x ∈ R) ∧ (x ≤ (⟦g⟧ : Game) ↔ x ∈ L) := by
  have lo : ∀ x ∈ S, x ≤ (⟦g⟧ : Game) → x ∈ L := by
    intro x hx h
    by_contra hn
    obtain ⟨i,rfl⟩ := (hg.2 x).1 ⟨hx,hn⟩
    exact right_not_le g i h
  have hi : ∀ x ∈ S, (⟦g⟧ : Game) ≤ x → x ∈ R := by
    intro x hx h
    by_contra hn
    obtain ⟨i,rfl⟩ := (hg.1 x).1 ⟨hx,hn⟩
    exact left_not_ge g i h
  intro x hx
  obtain ⟨y,rfl,yl,yr⟩ := hs x hx
  refine ⟨⟨hi _ hx,fun h => options_le.2 ⟨?_,?_⟩⟩,⟨lo _ hx,fun h => options_le.2 ⟨?_,?_⟩⟩⟩
  · intro i le
    have m := (hg.1 _).2 ⟨i,rfl⟩
    exact m.2 (up m.1 le h)
  · exact fun i le => right_not_le y i (sep (lo _ (yr i) le) h)
  · exact fun i le => left_not_ge y i (sep h (hi _ (yl i) le))
  · intro i le
    have m := (hg.2 _).2 ⟨i,rfl⟩
    exact m.2 (down m.1 le h)

theorem forms {S : Set Game.{u}} [Small.{u} S] (L R : Set Game.{u}) :
    ∃ g, HasOptions g (S \ R) (S \ L) := by
  have : Small.{u} (S \ R : Set Game) := small_of_injective (Set.inclusion_injective Set.diff_subset)
  have : Small.{u} (S \ L : Set Game) := small_of_injective (Set.inclusion_injective Set.diff_subset)
  exact realize_sets _ _

end Dissertation.Phase2.Cuesta.Lurie
