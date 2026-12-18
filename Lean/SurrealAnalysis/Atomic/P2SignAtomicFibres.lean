import SurrealAnalysis.Atomic.P2SignAtomicSimple

/-! A full fiber need not be a small set. Its representative minimizes
birthday uniquely and its projection to a strict tree is small. -/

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
open Dissertation.B047 (posDom)
open Dissertation.B045 (Address.prefix_unique)

theorem large_interval {S : Set Surreal.{u}} (v : x < y) (t : Set.Icc x y ⊆ S) :
    ¬ Small.{u} S := by
  intro m
  let A : Sides.{u} := ⟨{x},Set.Ioc x y⟩
  letI : Small.{u} A.L := stage_small _ (succ (length x))
    (fun z w => by rw [show z = x from w]; exact lt_succ _)
  letI : Small.{u} A.R := small_subset (show Set.Ioc x y ⊆ S from
    fun z p => t ⟨p.1.le,p.2⟩)
  have w : Separated A := by
    intro a e b p
    exact (show a = x from e).trans_lt p.1
  obtain ⟨z,q,_⟩ := small_value w
  exact lt_irrefl _ (q.1.2 z ⟨q.1.1 _ rfl,(q.1.2 _ ⟨v,le_rfl⟩).le⟩)

namespace Family
variable {I : Type} (F : Family.{u} I)

theorem minimum (x : Surreal.{u}) :
    IsLeast {a | ∃ y ∈ F.fibre x, length y = a} (length (F.rep x)) := by
  refine ⟨⟨_,F.representatives.mem x,rfl⟩,?_⟩
  rintro _ ⟨y,t,rfl⟩
  exact (F.representatives.simple _ _ t).1

theorem minimum_unique (p : y ∈ F.fibre x) :
    length y = length (F.rep x) ↔ y = F.rep x :=
  ⟨fun t => Dissertation.B045.Address.prefix_unique ⟨le_rfl,fun _ _ => rfl⟩ (F.representatives.simple _ _ p) t,
    fun t => congrArg length t⟩

theorem trace (x : Surreal.{u}) (T : Ordinal.{u}) :
    Small.{u} (F.fibre x ∩ tree T : Set Surreal.{u}) ∧
    ((F.fibre x ∩ tree T).Nonempty ↔ length (F.rep x) < T) :=
  ⟨stage_small _ T (fun _ t => t.2),F.representatives.witness x⟩

theorem restrict {T : Ordinal.{u}} (t : Preserves F.rep T) :
    F.rep '' tree T = Set.range F.rep ∩ tree T ∧
    ∀ x, (F.fibre x ∩ tree T).Nonempty ↔ x ∈ tree T :=
  ⟨exact_image F.prior t,F.representatives.index_iff t⟩

theorem proper (x : Surreal.{u}) (i : I) (w : F.rep x < F.up i (F.rep x)) :
    ¬ Small.{u} (F.fibre x) := by
  apply large_interval w
  rintro y ⟨p,q⟩
  have m := (F.large _).above p
  obtain ⟨k,r⟩ := F.init _ m
  exact ⟨m,⟨k,p.trans r⟩,⟨i,q⟩⟩

end Family

def SimplestLevel (l : Unary.{u}) (x : Surreal.{u}) :=
  Large x ∧ ∀ y, Large y → Level l x y → Extends x y

namespace Pair
variable (s : Pair e l)

theorem l_simple : x ∈ Set.range s.lambda ↔ SimplestLevel l x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨s.levels.large _,fun y p q =>
      s.levels.representatives.simple _ y ⟨p,(s.level_iff (s.levels.large _) p).mp q⟩⟩
  rintro ⟨p,w⟩
  obtain ⟨z,t⟩ := s.levels.covers p
  exact ⟨z,antisymm (s.levels.representatives.simple _ _ t)
    (w _ (s.levels.large z) ((s.level_iff p (s.levels.large _)).mpr (s.levels.same_symm t.2)))⟩

theorem l_proper (x : Surreal.{u}) : ¬ Small.{u} (s.levels.fibre x) := by
  apply s.levels.proper x (0,1)
  change s.lambda x < e (low (1+1) * l (s.lambda x))
  have p := s.levels.large x
  have u : l (s.lambda x) < low (1+1) * l (s.lambda x) := by
    rw [low_next,unit_low]
    exact lt_mul_of_one_lt_left (s.large_log p).pos (lt_add_one _)
  exact (s.exp_log p.pos).symm.trans_lt (s.mono u)

end Pair

namespace Inputs
variable (s : Inputs e l)

theorem k_proper (x : Surreal.{u}) : ¬ Small.{u} (s.expLog.fibre x) :=
  s.expLog.proper _ 1 (s.exp_high (s.expLog.large _))

include s in
theorem characterization : SimplestLevel l x ↔ LogAtomic l x := s.l_simple.symm.trans s.lambda_iff

theorem eps_member (d : Ordinal.{u}) : ι (eps d) ∈ Set.range s.lambda := by
  have q : Large (ι (eps d)) := fun n =>
    toSurreal.strictMono ((nat_lt_omega0 n).trans (omega_lt_eps _))
  obtain ⟨z,t⟩ := s.levels.covers q
  refine ⟨z,?_⟩
  by_contra n
  have p : Prior (s.lambda z) (ι (eps d)) := ⟨s.levels.representatives.simple z _ t,n⟩
  have w := s.exp_closed d _ ((prior_shorter p).trans_eq (length_ordinal _))
  have r := s.reaches_expLog (s.levels.large _) t.2.2
  exact (r.trans_le (le_length _)).not_le (toSurreal.monotone w.le)

include s in
theorem eps_proper : Set.range (fun d => ι (eps.{u} d)) ⊂ {x | LogAtomic l x} := by
  constructor
  · rintro _ ⟨d,rfl⟩
    exact s.lambda_iff.mp (s.eps_member d)
  intro bad
  obtain ⟨d,t⟩ := bad (show ι omega0 ∈ {x | LogAtomic l x} from
    s.lambda_iff.mp ⟨0,s.l_zero⟩)
  exact (omega_lt_eps d).ne' (toSurreal.injective t)

end Inputs
end Dissertation.Phase2.Signs.Atomic
