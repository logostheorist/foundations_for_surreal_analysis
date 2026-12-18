import SurrealAnalysis.Runs.P2SignStretchPairs
import SurrealAnalysis.Runs.P2SignEpsilonObstruction

/-! B174. The single external input is Gonshor 5.11(a) on the omega map.
The root calculation, ordinal agreement and direction of a child are independent
of that input. No assertion about a word at a positive level is assumed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Stretch
open Ordinal _root_.Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero phi phi_normal phi_fixed)
open Dissertation.SurdReview (Prior prior_shorter)
open Omega
variable {x y z : Surreal.{u}} {i j t a : Ordinal.{u}} {s : Bool}

open OmegaLimit Veblen
local notation "pairs" => Dissertation.B045.phi

theorem zero_word (a : Ordinal.{u}) :
    Run 0 (Phi a 0) true (phi a 0) := by rw [root]; exact ordinal_run _

theorem minus_child (h : 0 < a) (x : Surreal.{u}) :
    Prior (Phi a x) (Phi a (child x false)) ∧
    (word (Phi a (child x false))).plus (length (Phi a x)) = false := by
  have r : Prior x (child x false) := (child_immediate x false).1
  have p := move_prior h r
  exact ⟨p,(branch (canonical_hierarchy.strict a) r p).symm.trans (last_sign _ _)⟩

/-- Corrected Corollary 2(3), valid also at the epsilon level.
The multiplier uses ordinal exponentiation and multiplication. -/
theorem higher_formula (base : BaseRule.{u}) (h : 0 < a) (hx : x ≠ 0) :
    Phi a x = joinPairs
      (fun i => if i = 0 ∨ alpha x i ≠ 0 then phi a (gamma x i) else 0)
      (fun i => phi a (gamma x i) ^ (omega0 ^ a) * beta x i) (pairs x) := by
  rw [formula base h hx]
  have e : right a x = fun i => phi a (gamma x i) ^ (omega0 ^ a) * beta x i := by
    funext i; rw [right,minus,if_neg h.ne']
  rw [e]; rfl

theorem alternating_count : count alternating.{u} = omega0 := by
  rw [count,countBefore,plus_total,plusCount,count_alternating,sum_limit _ _ isLimit_omega0]
  refine le_antisymm (Ordinal.iSup_le fun k => ?_) (le_of_not_gt fun g => ?_)
  · obtain ⟨n,e⟩ := lt_omega0.mp k.property
    rw [e]
    have u := finite_gamma.{u} n
    rw [gamma,sum_succ,finite_alpha] at u
    exact ((Ordinal.le_add_right _ _).trans_eq u).trans
      (isLimit_omega0.succ_lt (nat_lt_omega0 n)).le
  obtain ⟨n,e⟩ := lt_omega0.mp g
  have l := Ordinal.le_iSup (fun k : Set.Iio omega0.{u} =>
    ordinalSum (alpha alternating) k.val) ⟨_,isLimit_omega0.succ_lt (nat_lt_omega0 n)⟩
  exact (lt_succ _).not_le ((finite_gamma n).symm.trans_le (l.trans_eq e))

theorem count_le_length (x : Surreal.{u}) : count x ≤ length x := by
  apply le_of_not_gt
  intro h
  have b := ((word x).rank_iff _ _ _).mp h
  exact b.not_le (((word x).increasing (positiveSign x)).id_le _)

theorem alternating_limit (base : BaseRule.{u}) (h : 0 < a) :
    length (Phi a alternating) = phi a omega0 ∧
    Run (Phi a alternating) (Phi a extended) false
      (phi a omega0 ^ (omega0 ^ a)) ∧
    alpha (Phi a extended) omega0 = 0 := by
  have law := hierarchy base a
  have c := law.count_image alternating
  rw [alternating_count] at c
  have b := canonical_hierarchy.bound a alternating
  rw [length_alternating] at b
  refine ⟨b.antisymm (c.symm.trans_le (count_le_length _)),?_,?_⟩
  · have r := law.step alternating false
    rw [alternating_count,width,if_neg (by decide : false ≠ true),minus,if_neg h.ne'] at r
    exact r
  rw [(pair_lengths h law (show omega0 < pairs extended from
    (lt_succ _).trans_eq count_extended.symm)).1]
  simp [left,empty_plus_at_limit,omega0_pos.ne']

theorem zeta_limit (base : BaseRule.{u}) :
    Run (Phi 2 alternating) (Phi 2 extended) false
      (phi 2 omega0 ^ (omega0 ^ (2 : Ordinal.{u}))) :=
  (alternating_limit base (show (0 : Ordinal.{u}) < 2 by norm_num)).2.1

theorem finite_level (base : BaseRule.{u}) (n : ℕ) (hx : x ≠ 0) :
    Phi (succ (n : Ordinal.{u})) x =
      joinPairs (left (succ n) x) (right (succ n) x) (pairs x) :=
  formula base (Ordinal.succ_pos _) hx

theorem limit_level (base : BaseRule.{u}) (l : IsLimit a) (hx : x ≠ 0) :
    Phi a x = joinPairs (left a x) (right a x) (pairs x) :=
  formula base l.pos hx

end Dissertation.Phase2.Signs.Stretch
