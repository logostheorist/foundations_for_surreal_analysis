import SurrealAnalysis.Cuts.BirthdayCuts
import SurrealAnalysis.Majorants.Equality
import Mathlib.Tactic.Linarith

/-! B219. Canonical pairs, existential witnesses and the two universal tests. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Branch
open Dissertation.SurdReview Dissertation.B060 Dissertation.B025 Ordinal
open scoped Classical
variable {x y a b : Surreal.{u}}

theorem positive_iff {S : Sides.{u}} (p : Presents S x) :
    0 < x ↔ ∃ l ∈ S.L, 0 ≤ l := by
  refine ⟨fun h => ?_,fun ⟨l,hl,e⟩ => e.trans_lt (p.1.1 l hl)⟩
  by_contra! hn
  have z : Presents S 0 := ⟨⟨hn,fun r hr => h.trans (p.1.2 r hr)⟩,
    by intro t _; rw [length_zero]; exact Ordinal.zero_le _⟩
  exact h.ne (unique_value z p)

def Pair (x a b : Surreal.{u}) := a ∈ (canonical x).L ∧ b ∈ (canonical x).R

theorem retain (e : Extends x y) (h : Pair x a b) : Pair y a b := by
  have t := canonical_interval.mpr e
  have l := t.1 a h.1
  have r := t.2 b h.2
  have chain {z : Surreal.{u}} (q : Prior z x) (n : z ≠ y) : Prior z y :=
    ⟨⟨q.1.1.trans e.1,fun i hi => (q.1.2 i hi).trans (e.2 i (hi.trans_le q.1.1))⟩,n⟩
  exact ⟨⟨chain h.1.1 l.ne,l⟩,chain h.2.1 r.ne',r⟩

theorem persistence (c : Surreal.{u} → Surreal → Surreal.{u}) (e : Extends x y)
    (h : ∃ a b, Pair x a b ∧ 0 ≤ c a b) : ∃ a b, Pair y a b ∧ 0 ≤ c a b :=
  let ⟨a,b,p,q⟩ := h
  ⟨a,b,retain e p,q⟩

private theorem bounded_cut (S : Sides.{u}) (T : Ordinal.{u}) (s : Separated S)
    (l : ∀ a ∈ S.L, length a < T) (r : ∀ b ∈ S.R, length b < T) :
    ∃ x, Presents S x ∧ length x ≤ T := by
  letI := stage_small S.L T l
  letI := stage_small S.R T r
  obtain ⟨x,p,_⟩ := small_value s
  let f := (equivShrink.{u} S.L).symm
  let g := (equivShrink.{u} S.R).symm
  refine ⟨x,p,birth_of_simplest (fun i => (f i).val) (fun i => (g i).val) x
    (fun i j => s _ (f i).property _ (g j).property) ?_ T
    (fun i => l _ (f i).property) (fun j => r _ (g j).property)⟩
  intro t ht kt
  apply p.2
  constructor
  · intro a ha
    obtain ⟨i,hi⟩ := f.surjective ⟨a,ha⟩
    simpa only [hi] using ht i
  · intro b hb
    obtain ⟨i,hi⟩ := g.surjective ⟨b,hb⟩
    simpa only [hi] using kt i

def affine (a b : Surreal.{u}) := b + 1 - (a+a)
def OldTest (x : Surreal.{u}) := ∀ a b, Pair x a b →
  length a < eps 0 → length b < eps 0 → 0 < affine a b

private theorem limit_eps (γ : Ordinal.{u}) : IsLimit (eps γ) := by
  rw [← eps_omega_fixed]
  exact isLimit_opow_left isLimit_omega0 (phi_pos zero_lt_one γ).ne'

/-- The first omitted node has only old predecessors. At its extension z
all old pairs still pass, while a new pair fails. The old test is inhabited. -/
theorem affine_failure :
    ∃ r w z : Surreal.{u}, length r = eps 0 ∧ length w < eps 1 ∧ length z < eps 1 ∧
      (∃ a b, Pair r a b) ∧ OldTest r ∧ OldTest z ∧ Pair z r w ∧ affine r w < 0 := by
  have o : length (1 : Surreal.{u}) < eps 0 := by
    rw [← emb_unit,length_ordinal]
    exact one_lt_phi zero_lt_one _
  let S : Sides.{u} := ⟨{1},{t | length t < eps 0 ∧ 1 < t}⟩
  obtain ⟨r,p,lr⟩ := bounded_cut S (eps 0)
    (by rintro _ rfl t ht; exact ht.2) (by rintro _ rfl; exact o) (fun _ h => h.1)
  have hr : 1 < r := p.1.1 _ rfl
  have er : length r = eps 0 :=
    lr.antisymm (le_of_not_gt fun h => lt_irrefl _ (p.1.2 r ⟨h,hr⟩))
  have pair : ∃ a b, Pair r a b := by
    obtain ⟨a,ha,_⟩ := (positive_iff (canonical_presents r)).mp (zero_lt_one.trans hr)
    let t := toSurreal (Order.succ (1 : Ordinal.{u}))
    have et : length t < eps 0 := by
      unfold t; rw [length_ordinal]
      exact (limit_eps 0).succ_lt (one_lt_phi zero_lt_one _)
    have rt : r < t := p.1.2 t ⟨et,by rw [← emb_unit]; exact toSurreal.strictMono (Order.lt_succ _)⟩
    by_contra h
    have ub := (canonical_presents r).2 t
      ⟨fun _ m => m.2.trans rt,fun b hb => False.elim (h ⟨a,b,ha,hb⟩)⟩
    exact et.not_le (er ▸ ub)
  let d := r - (1-r)
  have rd : r < d := by unfold d; linarith only [hr]
  have ld : length d < eps 1 := sub_closed (eps_omega_fixed 1)
    (lr.trans_lt eps_zero_lt_eps_one) (sub_closed (eps_omega_fixed 1)
      (o.trans eps_zero_lt_eps_one) (lr.trans_lt eps_zero_lt_eps_one))
  let W : Sides.{u} := ⟨{r},insert d S.R⟩
  let T := Order.succ (max (eps 0) (length d))
  have t0 : eps 0 < T := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have t1 : T < eps 1 := (limit_eps 1).succ_lt (max_lt eps_zero_lt_eps_one ld)
  obtain ⟨w,q,lw⟩ := bounded_cut W T
    (by intro a ha b hb; rw [show a = r from ha]; rcases hb with h|h; rw [show b = d from h]; exact rd; exact p.1.2 b h)
    (by intro a ha; rw [show a = r from ha]; exact lr.trans_lt t0)
    (by intro b hb; rcases hb with h|h; rw [show b = d from h]; exact (le_max_right _ _).trans_lt (Order.lt_succ _); exact h.1.trans t0)
  have rw' : r < w := q.1.1 _ rfl
  have wd : w < d := q.1.2 _ (.inl rfl)
  let Z : Sides.{u} := ⟨{r},{w}⟩
  obtain ⟨z,k,lz⟩ := bounded_cut Z (Order.succ T)
    (by intro a ha b hb; rw [show a = r from ha, show b = w from hb]; exact rw')
    (by intro a ha; rw [show a = r from ha]; exact (lr.trans_lt t0).trans (Order.lt_succ _))
    (by intro a ha; rw [show a = w from ha]; exact lw.trans_lt (Order.lt_succ _))
  have rz : r < z := k.1.1 _ rfl
  have zw : z < w := k.1.2 _ rfl
  have sz : Between S z :=
    ⟨fun _ h => (p.1.1 _ h).trans rz,fun _ h => zw.trans (q.1.2 _ (.inr h))⟩
  have wz : Between W z := ⟨by intro a ha; rw [show a = r from ha]; exact rz,fun _ h => zw.trans (q.1.2 _ h)⟩
  have old {x : Surreal.{u}} (s : Between S x) : OldTest x := by
    intro a b h ha _
    have lo : a ≤ 1 := le_of_not_gt fun g => h.1.2.not_le (s.2 a ⟨ha,g⟩).le
    have hi : 1 < b := (s.1 _ rfl).trans h.2.2
    exact sub_pos.mpr (add_lt_add_of_lt_of_le (lo.trans_lt hi) lo)
  refine ⟨r,w,z,er,lw.trans_lt t1,lz.trans_lt ((limit_eps 1).succ_lt t1),
    pair,old p.1,old sz,⟨⟨⟨simplest p sz,rz.ne⟩,rz⟩,⟨simplest q wz,zw.ne'⟩,zw⟩,?_⟩
  unfold d at wd
  unfold affine
  linarith only [wd]

end Dissertation.Phase2.Branch
