import SurrealAnalysis.Transfer.P2WitnessTerms
import SurrealAnalysis.Theories.Obstruction

/-! The set language in Proposition N, with a symbol for each derived
finite term, and a binary strict-order relation. The test asks for
a marked point above the named parameter. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language Dissertation.B060
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Facts

inductive OrderSymbol : ℕ → Type where
  | lt : OrderSymbol 2

def language : Language.{u,u} :=
  ⟨fun n => ULift.{u} (Expr n),fun n => ULift.{u} (OrderSymbol n)⟩

def order {K : Type v} [LT K] : ∀ {n}, OrderSymbol n → (Fin n → K) → Prop
  | _,.lt,x => x 0 < x 1

instance interpreted (K : Type v) [LinearOrderedField K] : language.{u}.Structure K where
  funMap f x := f.down.run x
  RelMap r := order r.down

def binary : language.{u}.Relations 2 := ⟨OrderSymbol.lt⟩
def mark : language.{u}.Functions 1 := ⟨Expr.mark (.var 0)⟩
def one : language.{u}.Functions 0 := ⟨Expr.nat 1⟩

def query : Matrix language.{u} :=
  let x : language.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
  let y : language.Term (Fin 1 ⊕ Fin 1) := .var (.inr 0)
  ⟨1,1,Term.equal (.func mark (fun _ => y)) (.func one (fun i => Fin.elim0 i)) ⊓
    binary.formula ![x,y]⟩

theorem query_qf : query.{u}.formula.IsQF :=
  BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
    (BoundedFormula.IsAtomic.rel _ _).isQF

def aboveMark : language.{u}.Formula (Fin 1) := query.formula.iExs id

theorem query_iff {K : Type v} [LinearOrderedField K] (x y : Fin 1 → K) :
    Sat query.{u} x y ↔ B064.mark 1 (y 0) = 1 ∧ x 0 < y 0 := by
  unfold Sat query
  dsimp only
  rw [Formula.realize_inf,Formula.realize_equal,Formula.realize_rel]
  change B064.mark 1 (y 0) = ((1 : ℕ) : K) ∧ x 0 < y 0 ↔ _
  rw [Nat.cast_one]

theorem above_iff {K : Type v} [LinearOrderedField K] (x : K) :
    aboveMark.{u}.Realize (fun _ => x) ↔ ∃ n : ℕ, x < n := by
  rw [aboveMark,Formula.realize_iExs]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨q,k⟩ := (query_iff.{u} (fun _ => x) y).mp h
    obtain ⟨n,e⟩ := (mark_iff _).mp q
    exact ⟨n,k.trans_eq e⟩
  · rintro ⟨n,h⟩
    exact ⟨fun _ => (n : K),(query_iff.{u} (fun _ => x) _).mpr
      ⟨(mark_iff _).mpr ⟨n,rfl⟩,h⟩⟩

abbrev base := ↥(epsilonField (eps_omega_fixed (0 : Ordinal.{u})))

def inc : ℝ →+* base.{u} :=
  real.codRestrict (epsilonField (eps_omega_fixed 0)) (fun x =>
    (real_length x).trans_lt (omega_in_epsilon 0))

theorem inc_strict : StrictMono inc.{u} := fun _ _ h => real_strict h

def distinguished : base.{u} :=
  ⟨Ordinal.toSurreal Ordinal.omega0,by
    rw [mem_epsilonField,length_ordinal]
    exact omega_in_epsilon _⟩

theorem no_above : ¬aboveMark.{u+1}.Realize (fun _ => distinguished.{u}) := by
  rw [above_iff]
  rintro ⟨n,h⟩
  have l : Ordinal.toSurreal Ordinal.omega0 < (epsilonField (eps_omega_fixed 0)).subtype
      (n : base.{u}) := h
  rw [map_natCast,← Compounds.Grid.nat_embedding] at l
  exact l.not_le (Ordinal.toSurreal.monotone (Ordinal.nat_lt_omega0 _).le)

theorem above_real (x : ℝ) : aboveMark.{u+1}.Realize (fun _ => inc.{u} x) := by
  obtain ⟨n,h⟩ := exists_nat_gt x
  exact (above_iff _).mpr ⟨n,(inc_strict h).trans_eq (map_natCast _ _)⟩

end Dissertation.Phase2.Witness.Naturals
