import SurrealAnalysis.Atomic.P2SignAtomicFamily

/-! The family recursion parametrizes its equivalence classes by the
simplest elements, preserves and reflects simplicity, and is uniform. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Dissertation.B025 (Extends Separated stage_small small_value simplest canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
local notation "ι" => Ordinal.toSurreal

namespace Family
variable {I : Type} (F : Family.{u} I)
variable {x y z : Surreal.{u}} {A : Sides.{u}}

theorem large (x : Surreal.{u}) : Large (F.rep x) := F.infinite (F.good x)

theorem spaced (h : x < y) : F.Far (F.rep x) (F.rep y) :=
  F.local_far h (F.good x) (F.good y) (fun _ _ => F.good _)

theorem strict : StrictMono F.rep := fun _ _ t => F.far_lt (F.large _) (F.spaced t)

theorem between (p : Between A x) : Between (F.cut F.rep A) (F.rep x) := by
  constructor
  · rintro _ (⟨n,rfl⟩|⟨a,l,i,rfl⟩)
    · exact F.lower_base (F.large _) n
    exact F.spaced (p.1 _ l) i
  rintro _ ⟨a,r,i,rfl⟩
  exact (F.far_down (F.large _) (F.large _)).mp (F.spaced (p.2 _ r)) i

theorem uniform (p : Presents A x) : Presents (F.cut F.rep A) (F.rep x) := by
  refine cofinal_value (F.good x) ?_ (F.between p.1)
  have d := inverse_domination p
  constructor
  · rintro _ (⟨n,rfl⟩|⟨a,l,i,rfl⟩)
    · exact ⟨_,.inl ⟨n,rfl⟩,le_rfl⟩
    obtain ⟨b,t,u⟩ := d.1 _ l
    exact ⟨_,.inr ⟨b,t,i,rfl⟩,F.mono i _ _ (F.large _) (F.large _) (F.strict.monotone u)⟩
  rintro _ ⟨a,r,i,rfl⟩
  obtain ⟨b,t,u⟩ := d.2 _ r
  exact ⟨_,⟨b,t,i,rfl⟩,F.down_mono i (F.large _) (F.large _) (F.strict.monotone u)⟩

theorem extends_rep (p : Extends x y) : Extends (F.rep x) (F.rep y) :=
  simplest (F.good x) (F.between (canonical_interval.mpr p))

theorem prior (x y : Surreal.{u}) (t : Prior x y) : Prior (F.rep x) (F.rep y) :=
  ⟨F.extends_rep t.1,F.strict.injective.ne t.2⟩

theorem prefix_iff : Extends x y ↔ Extends (F.rep x) (F.rep y) := by
  refine ⟨F.extends_rep,?_⟩
  intro t
  have b := canonical_interval.mpr t
  exact canonical_interval.mp
    ⟨fun z p => F.strict.lt_iff_lt.mp (b.1 _ ⟨F.prior z x p.1,F.strict p.2⟩),
     fun z p => F.strict.lt_iff_lt.mp (b.2 _ ⟨F.prior z x p.1,F.strict p.2⟩)⟩

def fibre (x : Surreal.{u}) := {z | Large z ∧ F.Same (F.rep x) z}

theorem representatives : Representatives F.rep F.fibre := by
  refine ⟨F.prior,fun x => ⟨F.large x,F.same_refl (F.large x)⟩,?_⟩
  rintro x z ⟨p,r,s⟩
  apply simplest (F.good x)
  constructor
  · rintro _ (⟨n,rfl⟩|⟨a,q,i,rfl⟩)
    · exact F.lower_base p n
    have f := F.spaced q.2
    by_contra! high
    exact F.far_iff.mp f (F.reaches_trans p (F.large a) r ⟨i,high⟩)
  rintro _ ⟨a,q,i,rfl⟩
  apply (F.far_down p (F.large a)).mp _ i
  apply F.far_iff.mpr
  intro high
  exact F.far_iff.mp (F.spaced q.2) (F.reaches_trans p (F.large x) high s)

theorem covers (p : Large z) : ∃ x, z ∈ F.fibre x := by
  let B : Sides.{u} :=
    ⟨{v | length v ≤ length z ∧ F.Far (F.rep v) z},
     {v | length v ≤ length z ∧ F.Far z (F.rep v)}⟩
  have sep : Separated B := fun _ l _ r => F.strict.lt_iff_lt.mp
    ((F.far_lt (F.large _) l.2).trans (F.far_lt p r.2))
  letI : Small.{u} B.L := stage_small _ (succ (length z)) (fun _ w => lt_succ_iff.mpr w.1)
  letI : Small.{u} B.R := stage_small _ (succ (length z)) (fun _ w => lt_succ_iff.mpr w.1)
  obtain ⟨x,t,_⟩ := small_value sep
  have k : Between (F.cut F.rep B) z := by
    constructor
    · rintro _ (⟨n,rfl⟩|⟨a,l,i,rfl⟩)
      · exact F.lower_base p n
      exact l.2 i
    rintro _ ⟨a,r,i,rfl⟩
    exact (F.far_down p (F.large a)).mp r.2 i
  have bound := (index_length F.prior x).trans ((F.uniform t).2 _ k)
  refine ⟨x,p,?_,?_⟩
  · by_contra v
    exact lt_irrefl _ (t.1.2 x ⟨bound,F.far_iff.mpr v⟩)
  by_contra v
  exact lt_irrefl _ (t.1.1 x ⟨bound,F.far_iff.mpr v⟩)

theorem unique (p : z ∈ F.fibre x) (q : z ∈ F.fibre y) : x = y := by
  have v := F.same_trans (F.large _) p.1 (F.large _) p.2 (F.same_symm q.2)
  exact le_antisymm (le_of_not_gt fun h => F.far_iff.mp (F.spaced h) v.1)
    (le_of_not_gt fun h => F.far_iff.mp (F.spaced h) v.2)

theorem initial : F.rep 0 = ι omega0 := by
  have m : Large (ι (omega0 : Ordinal.{u})) := fun n => toSurreal.strictMono (nat_lt_omega0 n)
  have z : Presents ⟨∅,∅⟩ (0 : Surreal.{u}) :=
    ⟨⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
      fun _ _ => length_zero.trans_le (Ordinal.zero_le _)⟩
  apply unique_value (F.uniform z)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ (⟨n,rfl⟩|⟨_,q,_⟩)
    · exact F.lower_base m n
    exact False.elim q
  · rintro _ ⟨_,q,_⟩
    exact False.elim q
  intro y t
  rw [length_ordinal]
  by_contra! bad
  obtain ⟨n,w⟩ := lt_omega0.mp bad
  obtain ⟨k,b⟩ := F.cofinal n
  have p : low n < y := b.trans_lt (t.1 _ (.inl ⟨k,rfl⟩))
  exact p.not_le ((le_length y).trans_eq (congrArg ι w))

end Family
end Dissertation.Phase2.Signs.Atomic
