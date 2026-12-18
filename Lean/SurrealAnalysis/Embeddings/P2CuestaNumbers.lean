import SurrealAnalysis.Fields.P2CuestaStages
import SurrealAnalysis.Games.P2GameCodes
import SurrealAnalysis.Trees.P2SignSequence
import SurrealAnalysis.Pairs.ProductCut

/-! §2.2. Numerical game forms, length stages and the simplicity rule. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

open Dissertation.B025 Dissertation.SurdReview Dissertation.B047
open Dissertation.B060 (length length_eq_numericBirthday)
open Dissertation.Phase2.Signs

theorem numeric_below {p g : PGame.{u}} (h : p.Subsequent g) (ng : g.Numeric) :
    p.Numeric := by
  unfold PGame.Subsequent at h
  induction h with
  | single m =>
    cases m with
    | moveLeft i => exact ng.moveLeft i
    | moveRight i => exact ng.moveRight i
  | tail _ m ih =>
    cases m with
    | moveLeft i => exact ih (ng.moveLeft i)
    | moveRight i => exact ih (ng.moveRight i)

theorem number_iff (g : PGame.{u}) :
    g.Numeric ↔ ∀ p, AtOrBelow p g → ∀ i j, p.moveLeft i < p.moveRight j := by
  constructor
  · rintro h p (rfl|k)
    · exact (PGame.numeric_def.1 h).1
    · exact (PGame.numeric_def.1 (numeric_below k h)).1
  · induction g using PGame.moveRecOn with
    | _ g il ir =>
      intro h
      have sub (p) (m : PGame.Subsequent p g) (y) (k : AtOrBelow y p) : AtOrBelow y g :=
        Or.inr (k.elim (fun e => e.symm ▸ m) (fun t => t.trans m))
      exact PGame.numeric_def.2 ⟨h g (.inl rfl),
        fun i => il i (fun p k => h p (sub _ (.moveLeft i) p k)),
        fun i => ir i (fun p k => h p (sub _ (.moveRight i) p k))⟩

theorem number_order (x y : Surreal.{u}) :
    Surreal.toGame x ≤ Surreal.toGame y ↔ x ≤ y := by
  obtain ⟨⟨p,h⟩,rfl,_⟩ := length_eq_numericBirthday x
  obtain ⟨⟨q,k⟩,rfl,_⟩ := length_eq_numericBirthday y
  rfl

theorem number_value (z : Game.{u}) :
    z ∈ Set.range Surreal.toGame ↔ ∃ p : PGame.{u}, p.Numeric ∧ (⟦p⟧ : Game) = z := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨p,h⟩,rfl,_⟩ := length_eq_numericBirthday x
    exact ⟨p,h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨Surreal.mk p h,rfl⟩

def numericOptions {p : PGame.{u}} (h : p.Numeric) : Sides.{u} :=
  ⟨Set.range (fun i => Surreal.mk _ (h.moveLeft i)),
    Set.range (fun j => Surreal.mk _ (h.moveRight j))⟩

theorem simplicity_rule {p : PGame.{u}} (h : p.Numeric) :
    Presents (numericOptions h) (Surreal.mk p h) := by
  have between : Between (numericOptions h) (Surreal.mk p h) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact Surreal.mk_moveLeft_lt_mk h i
    · rintro _ ⟨i,rfl⟩
      exact Surreal.mk_lt_mk_moveRight h i
  obtain ⟨y,m,_⟩ := exists_value ⟨_,between⟩
  obtain ⟨⟨g,hg⟩,rfl,e⟩ := length_eq_numericBirthday y
  change Presents (numericOptions h) (Surreal.mk g hg) at m
  rcases lt_trichotomy (Surreal.mk g hg) (Surreal.mk p h) with l|eq|l
  · rcases (PGame.lt_iff_exists_le hg h).1 l with ⟨i,k⟩|⟨i,k⟩
    · exact False.elim ((m.1.1 _ ⟨i,rfl⟩).not_le k)
    have le : Surreal.mk _ (hg.moveRight i) ≤ Surreal.mk p h := k
    have b := Surreal.mk_lt_mk_moveRight hg i
    exact False.elim ((earlierRight hg i e).not_le (m.2 _ ⟨fun _ j => (m.1.1 _ j).trans b,
      fun _ j => le.trans_lt (between.2 _ j)⟩))
  · exact eq ▸ m
  · rcases (PGame.lt_iff_exists_le h hg).1 l with ⟨i,k⟩|⟨i,k⟩
    · have le : Surreal.mk p h ≤ Surreal.mk _ (hg.moveLeft i) := k
      have b := Surreal.mk_moveLeft_lt_mk hg i
      exact False.elim ((earlierLeft hg i e).not_le (m.2 _ ⟨fun _ j => (between.1 _ j).trans_le le,
        fun _ j => b.trans (m.1.2 _ j)⟩))
    · exact False.elim ((m.1.2 _ ⟨i,rfl⟩).not_le k)

theorem stage_numbers (T : Ordinal.{u}) (x : Surreal.{u}) :
    x ∈ through T ↔ ∃ A : Sides.{u}, A.L ⊆ prior T ∧ A.R ⊆ prior T ∧
      Separated A ∧ Presents A x := by
  change length x < Order.succ T ↔ _
  rw [Order.lt_succ_iff]
  constructor
  · intro le
    have p := split_value le
    exact ⟨Dissertation.B025.splitAt T x,fun _ h => h.1,fun _ h => h.1,separated p.1,p⟩
  · rintro ⟨A,l,r,_,h⟩
    by_contra! k
    let y := restrict x T k.le
    have e : length y = T := length_restrict _ _
    have b := birthday_cone.2 (show Extends y x from restrict_prefix _ _)
    have m : Between A y := by
      constructor
      · intro z hz
        have d : length z < length y := e.symm ▸ (show length z < T from l hz)
        rcases lt_trichotomy z y with a|rfl|a
        · exact a
        · exact False.elim (lt_irrefl _ d)
        · exact False.elim ((b.2 _ ⟨d,a⟩).not_le (h.1.1 _ hz).le)
      · intro z hz
        have d : length z < length y := e.symm ▸ (show length z < T from r hz)
        rcases lt_trichotomy y z with a|eq|a
        · exact a
        · exact False.elim (d.ne (congrArg length eq.symm))
        · exact False.elim ((b.1 _ ⟨d,a⟩).not_le (h.1.2 _ hz).le)
    exact k.not_le ((h.2 y m).trans_eq e)

theorem stage_zero : through (0 : Ordinal.{u}) = {0} := by
  ext x
  change length x < Order.succ 0 ↔ x = 0
  rw [Order.lt_succ_iff,Ordinal.le_zero,length_eq_zero_iff]

theorem canonical_sets (x : Surreal.{u}) :
    Small.{u} (canonical x).L ∧ Small.{u} (canonical x).R :=
  ⟨stage_small _ (length x) (fun _ h => prior_shorter h.1),
    stage_small _ (length x) (fun _ h => prior_shorter h.1)⟩

theorem shorter_not_prior :
    ∃ x y : Surreal.{u}, length x < length y ∧ ¬ Prior x y := by
  let a : Sequence.{u} := ⟨1,fun _ => false⟩
  let b : Sequence.{u} := ⟨Order.succ 1,fun _ => true⟩
  refine ⟨Signs.realize a,Signs.realize b,?_,?_⟩
  · rw [length_realize,length_realize]
    exact Order.lt_succ _
  · intro h
    have e := h.1.2 0 (by change 0 < length (Signs.realize a); rw [length_realize]; exact zero_lt_one)
    rw [realize_sign a 0 zero_lt_one,realize_sign b 0 (zero_lt_one.trans (Order.lt_succ _))] at e
    contradiction

theorem stage_game_zero : ValueStage (0 : Ordinal.{u}) = {0} := by
  ext z
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨_,_⟩ := PGame.birthday_eq_zero.1 (Ordinal.le_zero.1 m)
    exact show (⟦p⟧ : Game) = 0 from le_antisymm
      (PGame.le_zero_of_isEmpty_leftMoves p) (PGame.zero_le_of_isEmpty_rightMoves p)
  · rintro rfl
    exact ⟨0,PGame.birthday_zero.le,rfl⟩

theorem cover_games : (⋃ T : Ordinal.{u}, ValueStage T) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x.birthday,(valueStage_iff _ _).2 le_rfl⟩

theorem game_least (x : Game.{u}) : IsLeast {T | x ∈ ValueStage T} x.birthday :=
  ⟨(valueStage_iff _ _).2 le_rfl,fun _ h => (valueStage_iff _ _).1 h⟩

def Interval (I : Set Game.{u}) : Prop := Set.OrdConnected I

end Dissertation.Phase2.Cuesta.Lurie
