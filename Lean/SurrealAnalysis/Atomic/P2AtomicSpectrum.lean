import SurrealAnalysis.Atomic.P2AtomicConcrete
import SurrealAnalysis.Exponential.P2ExpSeries
import SurrealAnalysis.Atomic.P2SignLambdaShift
import SurrealAnalysis.Atomic.P2SignAtomicOmission

/-! Proposition Z. Use the same constructed maps throughout.
Keep the exponential laws and the two closure assertions visible. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic.Concrete
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta

structure Laws : Prop where
  add : ∀ a b : Surreal.{u}, candidate (a+b) = candidate a * candidate b
  exp_closed : ∀ d, Preserves candidate.{u} (eps d)
  log_closed : ∀ d (y : Surreal.{u}), 0 < y → length y < eps d → length (logValue y) < eps d
  scale : Dissertation.ExpDiagram.Relation candidate.{u} Growth.g

theorem from_series
    (add : ∀ a b : Surreal.{u}, candidate (a+b) = candidate a * candidate b)
    (ec : ∀ d, Preserves candidate.{u} (eps d))
    (lc : ∀ d (y : Surreal.{u}), 0 < y → length y < eps d → length (logValue y) < eps d)
    (formula : NormalForm.Series.ExpFormula.{u}) : Laws.{u} :=
  ⟨add,ec,lc,NormalForm.Series.scale_of_formula formula⟩

theorem system (s : Laws.{u}) : Inputs candidate.{u} logValue :=
  ⟨pair s.add,s.exp_closed,s.log_closed,s.scale⟩

def Classification (f : Surreal.{u} → Surreal.{u}) (C : Surreal.{u} → Set Surreal.{u}) :=
  IsLeast {T | 0 < T ∧ Preserves f T} (zeta 0) ∧
  ∀ T : Ordinal.{u}, 0 < T →
    (Preserves f T ↔ ∃ i, T = zeta i ∨ T = Order.succ (zeta i)) ∧
    (FieldTree candidate logValue T ∧ Preserves f T ↔ ∃ i, T = zeta i) ∧
    (Preserves f T → ∀ a, ((C a ∩ tree T).Nonempty ↔ f a ∈ tree T) ∧
      (f a ∈ tree T ↔ a ∈ tree T) ∧ C a ∩ tree T ⊂ C a)

theorem classify {I : Type} (F : Family.{u} I) (b : Bounds F.rep)
    (a : Analytic candidate.{u} logValue) (big : ∀ x, ¬ Small.{u} (F.fibre x)) :
    Classification F.rep F.fibre := by
  refine ⟨b.first,fun T p => ⟨b.spectrum.trans (or_iff_right p.ne'),field_spectrum a b,?_⟩⟩
  intro h x
  obtain ⟨_,t⟩ := F.trace x T
  refine ⟨t,t.symm.trans ((F.restrict h).2 x),Set.inter_subset_left,?_⟩
  intro k
  exact big x (Dissertation.B025.stage_small _ T (fun _ m => (k m).2))

theorem spectrum (s : Laws.{u}) :
    Classification (system s).kappa (system s).expLog.fibre ∧
    Classification (system s).lambda (system s).levels.fibre ∧
    IsLeast {T | 0 < T ∧ Preserves (system s).kappa T ∧ Preserves (system s).lambda T}
      (zeta 0) :=
  ⟨classify _ (system s).kappa_bounds (system s).analytic (system s).k_proper,
   classify _ (system s).lambda_bounds (system s).analytic (system s).l_proper,
   first_pair (system s).kappa_bounds (system s).lambda_bounds⟩

theorem shifted_witnesses (s : Laws.{u}) {T : Ordinal.{u}}
    (closed : Preserves (system s).lambda T) (next : ∀ x ∈ tree T, x + 1 ∈ tree T)
    {x : Surreal.{u}} (p : x ∈ tree T) :
    ∃ y ∈ tree T, ∃ z ∈ tree T, y = (system s).lambda x ∧
      z = (system s).lambda (x+1) ∧ z = candidate y :=
  ⟨_,closed x p,_,closed _ (next x p),rfl,rfl,(system s).shift x⟩

theorem common_zero (s : Laws.{u}) : ∃ y : Surreal.{u},
    (system s).kappa 0 = y ∧ (system s).lambda 0 = y ∧ ∀ n : ℕ, (n : Surreal) < y := by
  refine ⟨_,(system s).k_zero,(system s).l_zero,fun n => ?_⟩
  rw [← low_nat]
  exact Ordinal.toSurreal.strictMono (Ordinal.nat_lt_omega0 n)

theorem real_obstruction (R S : ℝ → ℝ → Prop)
    (unique : ∀ y z, R 0 y → R 0 z → y = z)
    (test : ∀ n : ℕ, ∃ y, R 0 y ∧ S 0 y ∧ (n : ℝ) < y) : False := by
  obtain ⟨y,h,_⟩ := test 0
  obtain ⟨n,t⟩ := exists_nat_gt y
  obtain ⟨z,k,_,b⟩ := test n
  exact t.not_le (b.le.trans_eq (unique z y k h))

end Dissertation.Phase2.Signs.Atomic.Concrete
