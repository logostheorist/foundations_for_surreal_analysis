import SurrealAnalysis.Compounds.P2CompoundExamples

/-! §3.1. Option terms for games. Each side uses only its required
variables. Preserve the displayed cofinality condition separately from
value invariance. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Play
open SetTheory
open scoped PGame

structure Family where
  index : Type u
  left : index → Prop
  right : index → Prop
  value : ∀ i, (left i → PGame.{u}) → (right i → PGame.{u}) → PGame.{u}

abbrev Choices (T : Family.{u}) (i : T.index) (x : PGame.{u}) :=
  (T.left i → x.LeftMoves) × (T.right i → x.RightMoves)

theorem choices_iff (T : Family.{u}) (i : T.index) (x : PGame.{u}) :
    Nonempty (Choices T i x) ↔
      (T.left i → Nonempty x.LeftMoves) ∧ (T.right i → Nonempty x.RightMoves) := by
  exact ⟨fun ⟨a,b⟩ => ⟨fun h => ⟨a h⟩,fun h => ⟨b h⟩⟩,
    fun ⟨a,b⟩ => ⟨fun h => (a h).some,fun h => (b h).some⟩⟩

theorem unused (T : Family.{u}) (i : T.index) (x : PGame.{u})
    (a : ¬T.left i) (b : ¬T.right i) : ∃! _ : Choices T i x, True :=
  ⟨⟨fun h => False.elim (a h),fun h => False.elim (b h)⟩,trivial,
    fun _ _ => Prod.ext (funext fun h => False.elim (a h)) (funext fun h => False.elim (b h))⟩

abbrev Args (T : Family.{u}) (x : PGame.{u}) := Σ i, Choices T i x

def run (T : Family.{u}) (x : PGame.{u}) (a : Args T x) :=
  T.value a.1 (fun h => x.moveLeft (a.2.1 h)) (fun h => x.moveRight (a.2.2 h))

structure Rule where
  left : Family.{u}
  right : Family.{u}

def output (T : Rule.{u}) (x : PGame.{u}) :=
  PGame.mk (Args T.left x) (Args T.right x) (run T.left x) (run T.right x)

def Tracks (T : Rule.{u}) :=
  ∀ x y, x ≈ y → Covers y x → Covers (output T y) (output T x)

def Invariant (T : Rule.{u}) :=
  ∀ x y, x ≈ y → Covers y x → output T x ≈ output T y

def Uniform (T : Rule.{u}) := Tracks T ∧ Invariant T

def UniformOn (T : Rule.{u}) (D : Set Game.{u}) :=
  ∀ x y, (⟦x⟧ : Game) ∈ D → x ≈ y → Covers y x →
    Covers (output T y) (output T x) ∧ output T x ≈ output T y

def GeneticOn (f : Game.{u} → Game.{u}) (D : Set Game.{u}) :=
  ∃ T : Rule.{u}, UniformOn T D ∧
    ∀ x : PGame.{u}, (⟦x⟧ : Game) ∈ D → (⟦output T x⟧ : Game) = f ⟦x⟧

theorem uniform_on {T : Rule.{u}} (h : Uniform T) (D : Set Game.{u}) : UniformOn T D :=
  fun x y _ e d => ⟨h.1 x y e d,h.2 x y e d⟩

theorem mutual_cofinal {T : Rule.{u}} (h : Tracks T) {x y : PGame.{u}}
    (a : Covers x y) (b : Covers y x) : output T x ≈ output T y :=
  covers_equiv (h _ _ (covers_equiv b a) a) (h _ _ (covers_equiv a b) b)

def noneUsed : Family.{u} :=
  ⟨PEmpty,(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i)⟩

def onLeft (f : PGame.{u} → PGame.{u}) : Family.{u} :=
  ⟨PUnit,fun _ => True,fun _ => False,fun _ l _ => f (l trivial)⟩

def onRight (f : PGame.{u} → PGame.{u}) : Family.{u} :=
  ⟨PUnit,fun _ => False,fun _ => True,fun _ _ r => f (r trivial)⟩

def leftArg {x : PGame.{u}} {f : PGame.{u} → PGame.{u}} (i : x.LeftMoves) : Args (onLeft f) x :=
  ⟨PUnit.unit,fun _ => i,fun h => False.elim h⟩

def rightArg {x : PGame.{u}} {f : PGame.{u} → PGame.{u}} (i : x.RightMoves) : Args (onRight f) x :=
  ⟨PUnit.unit,fun h => False.elim h,fun _ => i⟩

def zero : Rule.{u} := ⟨noneUsed,noneUsed⟩
def identity : Rule.{u} := ⟨onLeft id,onRight id⟩

theorem zero_value (x : PGame.{u}) : output zero x ≈ 0 := by
  apply covers_equiv
  · exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  · exact ⟨fun i => PEmpty.elim i.1,fun i => PEmpty.elim i.1⟩

theorem zero_uniform : Uniform zero.{u} := by
  constructor
  · exact fun _ _ _ _ => ⟨fun i => PEmpty.elim i.1,fun i => PEmpty.elim i.1⟩
  · exact fun x y _ _ => PGame.Equiv.trans (zero_value x) (PGame.Equiv.symm (zero_value y))

theorem identity_value (x : PGame.{u}) : output identity x ≈ x := by
  apply covers_equiv
  · exact ⟨fun i => ⟨leftArg i,le_rfl⟩,fun j => ⟨rightArg j,le_rfl⟩⟩
  · exact ⟨fun i => ⟨i.2.1 trivial,le_rfl⟩,fun j => ⟨j.2.2 trivial,le_rfl⟩⟩

theorem identity_uniform : Uniform identity.{u} := by
  constructor
  · intro x y _ h
    constructor
    · intro i
      obtain ⟨j,e⟩ := h.1 (i.2.1 trivial)
      exact ⟨leftArg j,e⟩
    · intro i
      obtain ⟨j,e⟩ := h.2 (i.2.2 trivial)
      exact ⟨rightArg j,e⟩
  · exact fun x y e _ => PGame.Equiv.trans (identity_value x)
      (PGame.Equiv.trans e (PGame.Equiv.symm (identity_value y)))

theorem basic_functions (D : Set Game.{u}) :
    GeneticOn (fun _ => 0) D ∧ GeneticOn id D :=
  ⟨⟨zero,uniform_on zero_uniform D,fun x _ => Quotient.sound (zero_value x)⟩,
    ⟨identity,uniform_on identity_uniform D,fun x _ => Quotient.sound (identity_value x)⟩⟩

/-- The displayed occurrence of the Left variable is real even though
the term always has value zero on an assignment. -/
def erase : Rule.{u} := ⟨onLeft (fun v => v-v),noneUsed⟩

theorem erase_tracks : Tracks erase.{u} := by
  intro x y _ h
  refine ⟨?_,fun i => PEmpty.elim i.1⟩
  intro i
  obtain ⟨j,_⟩ := h.1 (i.2.1 trivial)
  exact ⟨leftArg j,(PGame.sub_self_equiv _).1.trans (PGame.sub_self_equiv _).2⟩

theorem erase_O : output erase (0 : PGame.{u}) ≈ 0 := by
  apply covers_equiv
  · exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  · exact ⟨fun i => isEmptyElim (α := PGame.LeftMoves (0 : PGame.{u})) (i.2.1 trivial),
      fun i => PEmpty.elim i.1⟩

theorem erase_Z : output erase Z.{u} ≈ 1 := by
  apply covers_equiv
  · constructor
    · intro i
      rw [PGame.one_moveLeft]
      exact ⟨leftArg PUnit.unit,(PGame.sub_self_equiv _).2⟩
    · exact fun i => isEmptyElim i
  · constructor
    · intro i
      refine ⟨default,?_⟩
      rw [PGame.one_moveLeft]
      exact (PGame.sub_self_equiv _).1
    · exact fun i => PEmpty.elim i.1

theorem one_way_fails : Tracks erase.{u} ∧ ¬Invariant erase.{u} := by
  have p : Covers Z.{u} 0 := ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  refine ⟨erase_tracks,fun h => ?_⟩
  have e := h 0 Z (PGame.Equiv.symm Z_zero) p
  exact PGame.zero_lt_one.not_le (erase_Z.2.trans (e.2.trans erase_O.1))

end Dissertation.Phase2.Compounds.Play
