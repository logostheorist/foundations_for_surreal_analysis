import SurrealAnalysis.NestedRank.EndpointTests
import SurrealAnalysis.Nested.P2NestedLeast
import SurrealAnalysis.NestedRank.Size
import SurrealAnalysis.NestedRank.UnitLevels

/-! §5 generalized nested rank. Test every ordered pair, including z,w
when the intervening value vanishes. Neither injectivity nor a monomial
image is part of this definition. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations.General
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Dissertation.Nested Dissertation.GeneralRank
open Dissertation.Selectors (Before Ordinary)
open scoped Dissertation.Phase2.Cuesta
variable {x y z w : Surreal.{u}} {g : Surreal.{u} → Surreal.{u}}

def layer (g : Surreal.{u} → Surreal.{u}) : ℕ → Surreal.{u} → Surreal.{u} → Prop
  | 0, x, y => Truncation x y
  | n+1, x, y => ∃ a b r z w, Selectors.Pure a ∧ Selectors.Pure b ∧
      r ≠ (0 : ℝ) ∧ Before z (g a * real (sgn r)) ∧
      Before z (g b * real r) ∧ Before z w ∧ Before (g b * real r) w ∧
      x = z + g a * real (sgn r) ∧ y = z + g b * real r + w ∧ layer g n a b

def relation (g : Surreal.{u} → Surreal.{u}) (x y : Surreal.{u}) :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∃ n, layer g n x y

def pred (g : Surreal.{u} → Surreal.{u}) := Strict (relation g)

theorem rank (wf : WellFounded (pred g)) (sm : ∀ x, Small.{u} {y // pred g y x}) :
    ∃! f : Surreal.{u} → Ordinal.{u}, IsRank (pred g) f ∧ f 0 = 0 := by
  letI := sm
  obtain ⟨f,h,k⟩ := (rank_iff.{u} (R := pred g)).mpr wf
  exact ⟨f,⟨h,rank_zero h (fun _ r => r.2.1 rfl)⟩,fun _ p => k _ p.1⟩

theorem edge (h : Edge g x y) : pred g x y := by
  obtain ⟨nx,ny,d,a,b,t,pa,pb,ab,_,k,p,hx,hy,l,m,n⟩ := h
  have v : ∃ r : ℝ, real r = t := by
    rcases k with rfl|rfl|rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨2,by rw [← one_add_one_eq_two,map_add,map_one,← one_add_one_eq_two]⟩
    exact ⟨1/2,by
      rw [real_half]
      apply (div_eq_iff (two_ne_zero : (2 : Surreal.{u}) ≠ 0)).mpr
      rw [mul_comm]
      exact (Surreal.double_powHalf_succ_eq_powHalf 0).symm⟩
  obtain ⟨r,rfl⟩ := v
  have u := real_strict.lt_iff_lt.mp ((map_zero real).trans_lt p)
  have e : real.{u} (sgn r) = 1 := by rw [sgn,if_pos u,map_one]
  refine ⟨nx,ny,⟨nx,ny,1,a,b,r,0,0,pa,pb,u.ne',?_,?_,?_,?_,?_,?_,coefficient_cut.mpr ab⟩,d⟩
  · rwa [e,mul_comm]
  · rwa [mul_comm]
  · intro i hi
    rw [Selectors.empty_support] at hi
    exact hi.elim
  · rwa [mul_comm]
  · rwa [e,mul_comm]
  rwa [mul_comm (g b)]

theorem cycle_obstruction :
    ¬ WellFounded (pred twoValues.{u}) ∧
    ¬ ∃ f : Surreal.{u} → Ordinal.{u}, IsRank (pred twoValues) f :=
  cycle_failure (fun _ _ => edge)

theorem size_obstruction : ¬ Small.{u} {x // pred gate.{u} x 1} :=
  not_small (fun _ _ => edge)

theorem block {r : ℝ} (a : Before z (real r)) (b : Before (real r) w)
    (c : Before z w) : RealBlock z (real r) (z + real r + w) := by
  by_cases h : r = 0
  · rw [h,map_zero,add_zero]
    left
    refine ⟨rfl,coefficient_cut.mp (agreement.mpr ?_)⟩
    intro e t d l
    rw [Scale.coeff_add,Pi.add_apply,disjoint_at c t d l,add_zero]
  right
  have m : unitScale.val * real.{u} r = real r := by rw [unit_val,one_mul]
  obtain ⟨i,j,_⟩ := standard ((standard_pair unitScale h).mp (m.symm ▸ a))
    ((standard_tail unitScale h).mp (m.symm ▸ b))
    (show z + real r + w = z + unitScale.val * real r + w by rw [m])
  refine ⟨unitScale,(unitScale.nonzero_iff).mp (by rw [j]; exact h),?_,i.symm,?_⟩
  · exact Dissertation.CutReview.om_strict.injective
      ((scale_value unitScale).trans (unit_val.trans Dissertation.CutReview.om_zero.symm))
  rw [term_eq,j,m]

theorem unit_inclusion (uG : UnitMap g) {n : ℕ} (t : layer g n x y) : Level g n x y := by
  induction n generalizing x y with
  | zero => exact coefficient_cut.mp t
  | succ n ih =>
    obtain ⟨a,b,r,z,w,pa,pb,nz,_,m,c,d,rfl,rfl,k⟩ := t
    have l := ih k
    have o : Ordinary a b := by
      rcases level_cases uG l with o|⟨e,v,h,_⟩
      · exact o
      exact ((pb.2 _ v).ne h.symm).elim
    have s : real.{u} (sgn r) = Selectors.sign (real r) := by
      have q : 0 < real.{u} r ↔ 0 < r := by rw [← real_strict.lt_iff_lt,map_zero]
      simp only [sgn,Selectors.sign,q]
      split <;> simp
    refine ⟨a,b,z,real r,pa,pb,l,(map_ne_zero_iff real real.injective).mpr nz,by rw [s,mul_comm],?_⟩
    rw [mul_comm (real r)]
    obtain ⟨_,h⟩ := uG pa pb o
    have v : ∃ t : ℝ, g b * real r = real t := by
      rcases h with h|h|h
      · exact ⟨0,by rw [h,zero_mul,map_zero]⟩
      · exact ⟨r,by rw [h,one_mul]⟩
      exact ⟨-r,by rw [h,neg_one_mul,map_neg]⟩
    obtain ⟨t,eq⟩ := v
    rw [eq] at m d ⊢
    exact block m d c

theorem unit_instance (uG : UnitMap g) :
    ∃! f : Surreal.{u} → Ordinal.{u}, IsRank (pred g) f := by
  apply unit_rank uG
  intro x y h
  obtain ⟨n,t⟩ := h.2.2.1.2.2
  exact ⟨n,unit_inclusion uG t⟩

theorem unit_prefix (v : UnitMap g) : RespectsPrefixes (relation g) := by
  intro x y h
  obtain ⟨n,t⟩ := h.2.2.1.2.2
  apply covered_prefix
  rcases level_cases v (unit_inclusion v t) with a|⟨e,m,_,eq⟩
  · exact .inl a
  exact .inr ⟨e,m,eq⟩

def InitialRanks (g : Surreal.{u} → Surreal.{u}) :=
  ∃! f : Surreal.{u} → Ordinal.{u}, IsRank (pred g) f ∧ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1

theorem initial_ranks (v : UnitMap g) (t : Edge g 1 2) : InitialRanks g := by
  obtain ⟨f,h,k⟩ := unit_instance v
  exact ⟨f,⟨h,at_zero h,first_ranks (unit_prefix v) (edge t).2.2.1 h⟩,fun _ q => k _ q.1⟩

theorem step_sign : InitialRanks Selectors.step.{u} ∧ InitialRanks Selectors.sign.{u} :=
  ⟨initial_ranks step_sign_unit.1 step_recheck.1,
    initial_ranks step_sign_unit.2 step_recheck.2.1⟩

end Dissertation.Phase2.Truncations.General
