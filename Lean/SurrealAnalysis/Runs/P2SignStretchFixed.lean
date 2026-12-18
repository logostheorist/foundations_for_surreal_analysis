import SurrealAnalysis.Runs.P2SignStretchWidths
import SurrealAnalysis.Runs.P2SignStretchBase

/-! The image of a child is the shortest common fixed extension on its side.
Continuity on unions of proper prefixes is inherited at every positive level. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Stretch
open Ordinal _root_.Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero phi phi_normal phi_fixed)
open Dissertation.SurdReview (Prior prior_shorter)
open Omega
variable {x y z : Surreal.{u}} {i j t a : Ordinal.{u}} {s : Bool}

open Veblen
open Dissertation.B025 (canonical_interval)

theorem move_prior (h : 0 < a) (p : Prior x y) : Prior (Phi a x) (Phi a y) :=
  ⟨canonical_hierarchy.prefix h p.1,(canonical_hierarchy.strict a).injective.ne p.2⟩

theorem reflect (h : 0 < a) (e : Extends (Phi a x) (Phi a y)) : Extends x y := by
  have q := canonical_interval.mpr e
  apply canonical_interval.mp
  exact ⟨fun z p => (canonical_hierarchy.strict a).lt_iff_lt.mp (q.1 _ ⟨move_prior h p.1,canonical_hierarchy.strict a p.2⟩),
    fun z p => (canonical_hierarchy.strict a).lt_iff_lt.mp (q.2 _ ⟨move_prior h p.1,canonical_hierarchy.strict a p.2⟩)⟩

theorem limits (h : 0 < a) (old : ∀ b < a, Continuous (Phi b)) :
    Continuous (Phi.{u} a) := by
  intro t v x l u
  let w := fun k => Phi a (v k)
  have p : ∀ k, Prior (w k) (Phi a x) := fun k => move_prior h (u.prior k)
  refine ⟨p,?_⟩
  let n := ⨆ k, length (w k)
  have b : n ≤ length (Phi a x) := Ordinal.iSup_le fun k => (p k).1.1
  let z := restrict (Phi a x) n b
  have e : length z = n := length_restrict _ _
  have q : Extends z (Phi a x) := restrict_prefix _ _
  have c : UnionAt w z := by
    constructor
    · intro k
      obtain ⟨j,hj⟩ := u.cofinal _ (prior_shorter (u.prior k))
      have r := prior_iff.mpr ⟨shorter_of_common (u.prior k).1 (u.prior j).1 hj.le,hj⟩
      have g : length (w k) < length z := (prior_shorter (move_prior h r)).trans_le
        ((Ordinal.le_iSup (fun i => length (w i)) j).trans_eq e.symm)
      exact prior_iff.mpr ⟨shorter_of_common (p k).1 q g.le,g⟩
    intro j g
    exact Ordinal.lt_iSup.mp (g.trans_eq e)
  have fixed (b) (g : b < a) : Phi b z = z := by
    have d := old b g l c
    have f : (fun k => Phi b (w k)) = w := funext fun k => canonical_hierarchy.fixed a b g _
    rw [f] at d
    exact d.unique c
  obtain ⟨y,hy⟩ := canonical_hierarchy.onto h fixed
  have r : Extends y x := reflect h (by rw [hy]; exact q)
  have eq : x = y := by
    by_contra ne
    obtain ⟨k,hk⟩ := u.cofinal _ (prior_shorter (show Prior y x from ⟨r,Ne.symm ne⟩))
    have m := move_prior h (prior_iff.mpr ⟨shorter_of_common r (u.prior k).1 hk.le,hk⟩)
    rw [hy] at m
    exact (prior_shorter m).not_le (c.prior k).1.1
  intro j g
  rw [eq,hy,e] at g
  exact Ordinal.lt_iSup.mp g

theorem branch {f : Surreal.{u} → Surreal.{u}} (hf : StrictMono f)
    (p : Prior x y) (q : Prior (f x) (f y)) :
    (word y).plus (length x) = (word (f y)).plus (length (f x)) := by
  have e : (word y).sym (length x) = (word (f y)).sym (length (f x)) := by
    rcases lt_or_gt_of_ne p.2 with l|l
    · exact (visible p.1 l).trans (visible q.1 (hf l)).symm
    exact (hidden p.1 l).trans (hidden q.1 (hf l)).symm
  rw [Dissertation.B045.Word.sym,Dissertation.B045.Word.sym,
    if_pos (show length x < (word y).len from prior_shorter p),
    if_pos (show length (f x) < (word (f y)).len from prior_shorter q)] at e
  revert e
  cases (word y).plus (length x) <;> cases (word (f y)).plus (length (f x)) <;> decide

theorem child_pre (h : 0 < a) (p : Run (Phi a x) (Phi a y) s t) (ht : 0 < t) :
    Extends (child x s) y := by
  have b : length (Phi a x) < length (Phi a y) := (lt_add_of_pos_right _ ht).trans_eq p.size.symm
  have q := prior_iff.mpr ⟨p.pre,b⟩
  have r : Prior x y := ⟨reflect h p.pre,fun e => q.2 (congrArg _ e)⟩
  have g := (branch (canonical_hierarchy.strict a) r q).trans (p.read _ le_rfl b)
  refine ⟨by change length (child x s) ≤ length y; rw [length_child]; exact succ_le_iff.mpr (prior_shorter r),?_⟩
  intro k hk
  change k < length (child x s) at hk
  rw [length_child] at hk
  rcases (lt_succ_iff.mp hk).eq_or_lt with e|l
  · rw [e,last_sign,g]
  rw [child_sign _ _ _ l.le,if_pos l,r.1.2 k l]


theorem Run.unique (p : Run x y s t) (q : Run x z s t) : y = z := by
  have e := p.size.trans q.size.symm
  refine prefix_unique ⟨e.le,?_⟩ (extends_refl z) e
  intro i h
  rcases lt_or_ge i (length x) with g|g
  · exact (p.pre.2 _ g).symm.trans (q.pre.2 _ g)
  exact (p.read _ g h).trans (q.read _ g (h.trans_eq e)).symm

theorem fixed_run (_h : 0 < a) (old : ∀ b < a, Law b)
    (e : count (Phi a x) = phi a (count x)) (p : Run (Phi a x) y s t) :
    (∀ b < a, Phi b y = y) ↔ ∀ b < a, block b (phi a (count x)) s t = t := by
  have rule (b) (l : b < a) := (old b l).run p
  constructor
  · intro k b l
    have r := rule b l
    rw [canonical_hierarchy.fixed a b l,k b l,e] at r
    exact (Ordinal.add_left_cancel _).mp (r.size.symm.trans p.size)
  intro k b l
  have r := rule b l
  rw [canonical_hierarchy.fixed a b l,e,k b l] at r
  exact r.unique p

theorem successor_sign (h : 0 < a) (old : ∀ b < a, Law b)
    (x : Surreal.{u}) (e : count (Phi a x) = phi a (count x)) (s : Bool) :
    Run (Phi a x) (Phi a (child x s)) s (width a (count x) s) := by
  obtain ⟨z,p⟩ := run_exists (Phi a x) s (width a (count x) s)
  have f := (fixed_run h old e p).mpr (fun _ l => block_fix h l _ _)
  obtain ⟨y,rfl⟩ := canonical_hierarchy.onto h f
  have q := canonical_hierarchy.prefix h (child_pre h p (width_pos _ _ _))
  have r := move_prior h (show Prior x (child x s) from (child_immediate x s).1)
  have d := p.shorten r.1 q
  have c := (fixed_run h old e d).mp (fun b l => canonical_hierarchy.fixed a b l _)
  have g : 0 < length (Phi a (child x s)) - length (Phi a x) := by
    apply (add_lt_add_iff_left (length (Phi a x))).mp
    rw [add_zero,← d.size]
    exact prior_shorter r
  have eq := prefix_unique q (extends_refl _) (le_antisymm q.1 (by
    change length (Phi a y) ≤ length (Phi a (child x s))
    rw [p.size]
    exact (add_le_add_left (block_least h g c) _).trans_eq d.size.symm))
  rw [eq]
  exact p

theorem hierarchy (base : BaseRule.{u}) (a : Ordinal.{u}) : Law a := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases eq_or_ne a 0 with rfl|n
    · exact law_zero base
    have h := Ordinal.pos_iff_ne_zero.mpr n
    have c : Continuous (Phi a) := limits h (fun b l => (ih b l).cont)
    exact ⟨c,fun x => successor_sign h ih x (count_by c (successor_sign h ih) x)⟩

end Dissertation.Phase2.Signs.Stretch
