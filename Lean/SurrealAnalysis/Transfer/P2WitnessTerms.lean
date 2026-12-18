import SurrealAnalysis.Transfer.P2WitnessNaturals
import SurrealAnalysis.BirthdayFields.P2SignSubfields
import Mathlib.Algebra.Order.Field.Subfield

/-! Proposition N. Actual finite terms in the ordered field with
the two characteristic functions and natural constants. We allow
totalized field inverses as well, a stronger preservation test. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Naturals
open Dissertation.SurdReview Dissertation.B060 Dissertation.Phase2.Cuesta
open Dissertation.Phase2.Signs.Facts
open scoped Classical

inductive Expr (n : ℕ) where
  | nat (i : ℕ)
  | var (i : Fin n)
  | plus (p q : Expr n)
  | neg (p : Expr n)
  | times (p q : Expr n)
  | inv (p : Expr n)
  | step (p : Expr n)
  | mark (p : Expr n)

variable {n : ℕ} {K : Type v} [LinearOrderedField K] {F : Type w} [LinearOrderedField F]

def Expr.run (x : Fin n → K) : Expr n → K
  | .nat i => i
  | .var i => x i
  | .plus p q => run x p + run x q
  | .neg p => -run x p
  | .times p q => run x p * run x q
  | .inv p => (run x p)⁻¹
  | .step p => B064.step (run x p)
  | .mark p => B064.mark 1 (run x p)

theorem map_step (i : K →+* F) (h : StrictMono i) (x : K) :
    i (B064.step x) = B064.step (i x) := by
  have p : i x < 0 ↔ x < 0 := by rw [← map_zero i,h.lt_iff_lt]
  simp [B064.step,p,apply_ite i]

theorem map_mark (i : K →+* F) (x : K) :
    i (B064.mark 1 x) = B064.mark 1 (i x) := by
  have p : (∃ n : ℕ, i x = n) ↔ ∃ n : ℕ, x = n := by
    refine exists_congr fun n => ?_
    rw [← map_natCast i n,i.injective.eq_iff]
  simp [B064.mark,p,apply_ite i]

theorem Expr.map (p : Expr n) (i : K →+* F) (h : StrictMono i) (x : Fin n → K) :
    i (p.run x) = p.run (i ∘ x) := by
  induction p <;> simp_all [run,map_step i h,map_mark]

theorem real_terms (p : Expr n) (x : Fin n → ℝ) :
    p.run (real.{u} ∘ x) = real (p.run x) := (p.map real real_strict _).symm

theorem epsilon_terms (p : Expr n) (γ : Ordinal.{u}) :
    TreeMap (fun x => p.run x) (eps γ) := by
  intro x h
  let A := epsilonField (eps_omega_fixed γ)
  let i := A.subtype
  let v : Fin n → A := fun j => ⟨x j,h j⟩
  have eq : i (p.run v) = p.run x := p.map i (fun _ _ l => l) v
  change length (p.run x) < eps γ
  rw [← eq]
  exact (p.run v).property

theorem term_ranks (p : Expr 1) :
    let f := fun x : Surreal.{u} => p.run (fun _ => x)
    VR f = 0 ∧ BVR f = 0 := by
  let f := fun x : Surreal.{u} => p.run (fun _ => x)
  have h : BVR f ≤ 0 := (uniform_iff _ 0).mpr fun γ x hx => by
    rw [zero_add] at hx ⊢
    exact epsilon_terms p γ _ (fun _ => hx)
  exact ⟨((bridge _).1.trans h).antisymm bot_le,h.antisymm bot_le⟩

theorem no_omega_constant (p : Expr 0) :
    p.run (fun i => Fin.elim0 i) ≠ Ordinal.toSurreal (Ordinal.omega0 : Ordinal.{u}) := by
  have q := real_terms.{u} p (fun i => Fin.elim0 i)
  rw [Subsingleton.elim (α := Fin 0 → Surreal.{u}) (fun i => Fin.elim0 i)
    (real ∘ (fun i => Fin.elim0 i)),q]
  obtain ⟨n,h⟩ := exists_nat_gt (p.run (fun i => Fin.elim0 i) : ℝ)
  have a := real_strict.{u} h
  rw [map_natCast,← Compounds.Grid.nat_embedding] at a
  exact (a.trans (Ordinal.toSurreal.strictMono (Ordinal.nat_lt_omega0 _))).ne

end Dissertation.Phase2.Witness.Naturals
