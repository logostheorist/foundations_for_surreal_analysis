import SurrealAnalysis.Atomic.P2AtomicOrbits

/-! B232. Separate adjunctions of the two actual recursive maps.
The log surrogate is only substituted on the proved orbits. -/
noncomputable section
universe u
namespace Dissertation.Phase2.AtomicAdmission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Compounds.Syntax Cuesta
open scoped Dissertation.Phase2.Cuesta Classical
local notation "W" => omegaMap
variable {x y z : Surreal.{u}} {A : Sides.{u}}
open Signs.Atomic (Large Controlled controlled_index controlled_lift ind_large scale_large low_nat)
open Signs.Atomic.Concrete (native_pair dominates)
open Compounds.Exponential (candidate logValue scale_law log_double_omega generated_candidate taylor_bounds)
local notation "E" => candidate
local notation "L" => logValue


open Signs.Atomic (Pair)
variable {I : Type}

structure Outer (F : Signs.Atomic.Family.{u} I) where
  left : I → Map1.{u}
  right : I → Map1.{u}
  gl : ∀ i, Generated (liftOne (left i))
  gr : ∀ i, Generated (liftOne (right i))
  el : ∀ i t, left i (F.rep t) = F.up i (F.rep t)
  er : ∀ i t, right i (F.rep t) = F.down i (F.rep t)

variable {F : Signs.Atomic.Family.{u} I}
def atomIdx (I : Type) : Bool → Type
  | false => ℕ ⊕ I
  | true => I

def atomRule (g : Outer F) : ∀ b, atomIdx I b → Line.{u}
  | false,.inl n => fixed (fun _ => F.base n) (.literal _)
  | false,.inr i => useSlot false _ (compose (g := g.left i) (g.gl i) (.coord 2))
  | true,i => useSlot true _ (compose (g := g.right i) (g.gr i) (.coord 2))

theorem atom_eval (g : Outer F) (x : Surreal.{u}) (A : Sides.{u}) :
    result (atomRule g) F.rep x A = F.cut F.rep A := by
  unfold result Signs.Atomic.Family.cut
  congr 1
  · ext y
    constructor
    · rintro ⟨i,a⟩
      change ℕ ⊕ I at i
      rcases i with n|i
      · exact .inl ⟨n,by simpa [atomRule,termVals,fixed,eq_comm] using a⟩
      obtain ⟨t,m,e⟩ := a
      exact .inr ⟨t,m,i,by simpa [atomRule,termVals,useSlot,triple,g.el,eq_comm] using e⟩
    rintro (⟨n,rfl⟩|⟨t,m,i,rfl⟩)
    · exact ⟨Sum.inl n,by simp [atomRule,termVals,fixed]⟩
    exact ⟨Sum.inr i,t,m,by simp [atomRule,useSlot,triple,g.el]⟩
  ext y
  constructor
  · rintro ⟨i,a⟩
    change I at i
    obtain ⟨t,m,e⟩ := a
    exact ⟨t,m,i,by simpa [atomRule,termVals,useSlot,triple,g.er,eq_comm] using e⟩
  rintro ⟨t,m,i,rfl⟩
  exact ⟨i,t,m,by simp [atomRule,useSlot,triple,g.er]⟩

theorem family_generated (g : Outer F) : Generated (liftOne F.rep) := by
  apply generate (atomRule g)
  intro x A p
  rw [atom_eval]
  exact F.uniform p

theorem exp_gen : Generated (liftOne candidate.{u}) := generated_candidate taylor_bounds

def kStock : Outer native_pair.{u}.expLog where
  left n := E^[n]
  right n := T^[n]
  gl := iter exp_gen
  gr := iter T_generated
  el _ _ := rfl
  er i t := kappa_iter t i

def lStock : Outer native_pair.{u}.levels where
  left i := Pair.upper E T (i.1+1) i.2
  right i := Pair.lower E T (i.1+1) i.2
  gl i := compose (g := E^[i.1+1]) (iter exp_gen _)
    (Generated.mul (.literal _) (iter T_generated _))
  gr i := compose (g := E^[i.1+1]) (iter exp_gen _) (div_const (iter T_generated _) _)
  el i t := by
    change Pair.upper E T _ _ (native_pair.lambda t) = Pair.upper E L _ _ (native_pair.lambda t)
    rw [Pair.upper,Pair.upper,lambda_iter]
  er i t := by
    change Pair.lower E T _ _ (native_pair.lambda t) = Pair.lower E L _ _ (native_pair.lambda t)
    rw [Pair.lower,Pair.lower,lambda_iter]

theorem kappa_generated : Generated (liftOne native_pair.{u}.kappa) :=
  family_generated kStock

theorem lambda_generated : Generated (liftOne native_pair.{u}.lambda) :=
  family_generated lStock

theorem both_generated : Generated (liftOne native_pair.{u}.kappa) ∧
    Generated (liftOne native_pair.{u}.lambda) :=
  ⟨kappa_generated,lambda_generated⟩

end Dissertation.Phase2.AtomicAdmission
