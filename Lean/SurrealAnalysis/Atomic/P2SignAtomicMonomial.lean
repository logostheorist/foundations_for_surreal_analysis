import SurrealAnalysis.Atomic.P2SignAtomicClasses

/-! Every simplest element of a level is a double monomial.
An ordinal representative has an ordinal index and ordinal exponents. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Dissertation.B025 (Extends Separated stage_small small_value simplest canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
local notation "ι" => Ordinal.toSurreal
variable {e l : Unary.{u}} {x y z : Surreal.{u}}
open Cuesta (ind ind_spec omega_first omega_prefix omega_div_lt omega_pos omega_nsmul Arch)
open Dissertation.B045 (Dom)

theorem antisymm (p : Extends x y) (q : Extends y x) : x = y :=
  Dissertation.B045.Address.prefix_unique p ⟨le_rfl,fun _ _ => rfl⟩ (le_antisymm p.1 q.1)

theorem ordinal_of_no_right (k : Unary.{u}) (p : StrictMono k)
    (t : ∀ a b, Prior a b → Prior (k a) (k b)) (r : k x = ι (length (k x))) :
    x = ι (length x) := by
  apply ordinal_value (canonical_presents x)
  intro y h
  apply no_right (length (k x)) (k y)
  rw [← r]
  exact ⟨t _ _ h.1,p h.2⟩

theorem omega_ordinal_arg (r : omegaMap x = ι (length (omegaMap x))) :
    x = ι (length x) :=
  ordinal_of_no_right omegaMap Dissertation.CutReview.om_strict
    (fun _ _ h => Cuesta.omega_prior_iff.mpr h) r

theorem Family.index_ordinal {I : Type} (F : Family.{u} I)
    (r : F.rep x = ι (length (F.rep x))) : x = ι (length x) :=
  ordinal_of_no_right F.rep F.strict F.prior r

theorem Family.member_ordinal {I : Type} (F : Family.{u} I)
    (p : Large (ι (a : Ordinal.{u}))) : ∃ b, ι a ∈ F.fibre (ι b) := by
  obtain ⟨z,t⟩ := F.covers p
  have r : F.rep z = ι (length (F.rep z)) := by
    rcases eq_or_ne (F.rep z) (ι a) with v|v
    · rw [v,length_ordinal]
    exact prior_ordinal ⟨F.representatives.simple _ _ t,v⟩
  refine ⟨length z,?_⟩
  rwa [← F.index_ordinal r]

namespace Pair
variable (s : Pair e l)
include s

theorem level_mono (p : 0 < x) (q : 0 < y) (w : Dom x y) :
    s.levels.Reaches (omegaMap x) (omegaMap y) := by
  obtain ⟨k,r⟩ := mul_le_of_dom p q w
  have t := Dissertation.CutReview.om_strict.monotone r
  rw [low_nat,← nsmul_eq_mul,omega_nsmul] at t
  refine ⟨(0,k),?_⟩
  change omegaMap x ≤ e (low (k+1) * l (omegaMap y))
  rw [s.exp_int,s.exp_log (omega_pos _)]
  exact t

theorem level_arch (p : 0 < x) (q : 0 < y) (w : Arch x y) :
    s.levels.Same (omegaMap x) (omegaMap y) :=
  ⟨s.level_mono p q w.1,s.level_mono q p w.2⟩

theorem lambda_first (x : Surreal.{u}) : s.lambda x = omegaMap (ind (s.lambda x)) := by
  have p := s.levels.large x
  have t := ind_spec p.pos.ne'
  have q := Atomic.scale_large (ind_large p)
  exact antisymm (s.levels.representatives.simple x _ ⟨q,(s.level_iff p q).mp ⟨0,t⟩⟩)
    (omega_first p.pos t)

theorem lambda_double (x : Surreal.{u}) :
    s.lambda x = omegaMap (omegaMap (ind (ind (s.lambda x)))) := by
  have p := ind_large (s.levels.large x)
  have t := ind_spec p.ne'
  have m := s.level_arch p (omega_pos _) t
  have u := omega_prefix (omega_first p t)
  have q := Atomic.scale_large (omega_pos (ind (ind (s.lambda x))))
  have r : s.levels.Same (s.lambda x) (omegaMap (omegaMap (ind (ind (s.lambda x))))) := by
    rw [← s.lambda_first] at m
    exact m
  refine antisymm (s.levels.representatives.simple x _ ⟨q,r⟩) ?_
  rw [← s.lambda_first] at u
  exact u

theorem lambda_ord (a : Ordinal.{u}) :
    ∃ b, s.lambda (ι a) = omegaMap (omegaMap (ι b)) := by
  let z := ind (ind (s.lambda (ι a)))
  have t : s.lambda (ι a) = omegaMap (omegaMap z) := s.lambda_double _
  have u := l_ordinal s.l_cut a
  rw [t] at u
  exact ⟨length z,by rw [← omega_ordinal_arg (omega_ordinal_arg u),t]⟩

end Pair
end Dissertation.Phase2.Signs.Atomic
