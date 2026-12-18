import SurrealAnalysis.Runs.P2SignStretch
import SurrealAnalysis.Hierarchy.P2SignSurjective
/-! A single sign law determines every run and all cumulative plus counts. -/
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

def minus (a p : Ordinal.{u}) := if a = 0 then omega0 ^ (p+1) else phi a p ^ (omega0 ^ a)
def width (a p : Ordinal.{u}) (s : Bool) := if s then phi a (p+1) else minus a p
def block (a p : Ordinal.{u}) (s : Bool) (t : Ordinal.{u}) :=
  if s then (if t = 0 then 0 else phi a (p+t)) else minus a p * t

theorem pos (a p : Ordinal.{u}) : 0 < phi a p := by
  rcases eq_or_ne a 0 with rfl|e
  · rw [Dissertation.B060.phi_zero]; exact opow_pos _ omega0_pos
  exact Dissertation.B060.phi_pos (Ordinal.pos_iff_ne_zero.mpr e) _

theorem minus_pos (a p : Ordinal.{u}) : 0 < minus a p := by
  unfold minus
  split
  · exact opow_pos _ omega0_pos
  exact opow_pos _ (pos _ _)

theorem absorb {p q : Ordinal.{u}} (h : q < phi a p) : q + phi a p = phi a p := by
  rcases eq_or_ne a 0 with rfl|e
  · rw [Dissertation.B060.phi_zero] at *
    exact add_omega0_opow h
  have b := phi_fixed (Ordinal.pos_iff_ne_zero.mpr e) p
  rw [Dissertation.B060.phi_zero] at b
  exact b ▸ add_omega0_opow (h.trans_eq b.symm)

structure Law (a : Ordinal.{u}) : Prop where
  cont : Continuous (Phi a)
  step : ∀ x s, Run (Phi a x) (Phi a (child x s)) s (width a (count x) s)

theorem root (a : Ordinal.{u}) : Phi a 0 = toSurreal (phi a 0) := by
  simpa only [Dissertation.B049.emb_zero] using canonical_hierarchy.agrees a 0

theorem ordinal_run (i : Ordinal.{u}) : Run 0 (toSurreal i) true i := by
  refine ⟨zero_prefix _,by simp [Dissertation.B060.length_ordinal],?_⟩
  intro k _ h
  rw [Dissertation.B060.length_ordinal] at h
  have g := toSurreal.strictMono h
  have b : Plus (toSurreal i) k := ⟨_,g,Dissertation.B060.length_ordinal k,le_rfl,g.le,
    fun y lo _ => (Dissertation.B060.length_ordinal k).trans_le
      (toSurreal.le_iff_le.mp (lo.trans (Dissertation.B060.le_length y)))⟩
  have q := symbol (toSurreal i) k
  rw [if_pos (h.trans_eq (Dissertation.B060.length_ordinal i).symm),if_pos b,
      Dissertation.B045.Word.sym,if_pos (show k < (word (toSurreal i)).len from h.trans_eq (Dissertation.B060.length_ordinal i).symm)] at q
  split at q
  · assumption
  contradiction

theorem ordinal_count (i : Ordinal.{u}) : count (toSurreal i) = i := by
  have p := ordinal_run i
  simpa [count,countBefore] using p.count_eq

theorem count_by (cont : Continuous (Phi a))
    (step : ∀ x : Surreal.{u}, count (Phi a x) = phi a (count x) →
      ∀ s, Run (Phi a x) (Phi a (child x s)) s (width a (count x) s)) (x : Surreal.{u}) :
    count (Phi a x) = phi a (count x) := by
  suffices ∀ t : Ordinal.{u}, ∀ x : Surreal.{u}, length x = t →
      count (Phi a x) = phi a (count x) from this _ x rfl
  intro t
  induction t using Ordinal.limitRecOn with
  | H₁ =>
    intro x e
    rw [length_eq_zero_iff.mp e,root,ordinal_count]
    simp [count,countBefore]
  | H₂ i ih =>
    intro x e
    have h := (lt_succ i).trans_eq e.symm
    let y := restrict x i h.le
    have b : length y = i := length_restrict _ _
    have p : signTree.Immediate y x :=
      ⟨prior_iff_restrict.mpr ⟨_,h,rfl⟩,by change length x = length y + 1; rw [e,b,Ordinal.add_one_eq_succ]⟩
    rw [recover_child p,(step y (ih _ b) _).count_eq,(single _ _).count_eq,ih _ b]
    cases (word x).plus (length y)
    · simp
    simp only [if_true,width]
    exact absorb ((phi_normal a).strictMono (lt_succ _))
  | H₃ i l ih =>
    intro x e
    have u := unionPrefix x l e
    letI : Nonempty (Set.Iio i) := ⟨⟨0,l.pos⟩⟩
    rw [(cont l u).count_eq,u.count_eq,(phi_normal a).map_iSup]
    exact iSup_congr fun k => ih k k.property _ (length_restrict _ _)


theorem Law.count_image (law : Law a) (x : Surreal.{u}) :
    count (Phi a x) = phi a (count x) := count_by law.cont (fun y _ => law.step y) x

theorem block_limit (a p : Ordinal.{u}) (l : IsLimit t) (s : Bool) :
    block a p s t = ⨆ k : Set.Iio t, block a p s k.val := by
  cases s
  · exact (isNormal_mul_right (minus_pos a p)).apply_of_isLimit l
  simp only [block,if_true,if_neg l.pos.ne']
  have n := (phi_normal a).trans (isNormal_add_right p)
  apply le_antisymm
  · change (phi a ∘ (p + ·)) t ≤ _
    rw [n.apply_of_isLimit l]
    apply Ordinal.iSup_le
    intro k
    have r := l.succ_lt k.property
    refine (n.monotone (le_succ k.val)).trans ?_
    refine le_trans ?_ (Ordinal.le_iSup (fun i : Set.Iio t =>
      if i.val = 0 then 0 else phi a (p+i.val)) ⟨_,r⟩)
    simp [Function.comp_apply,Ordinal.succ_ne_zero]
  apply Ordinal.iSup_le
  intro k
  split
  · exact Ordinal.zero_le _
  exact n.monotone k.property.le

theorem Law.run (law : Law a) (r : Run x y s t) :
    Run (Phi a x) (Phi a y) s (block a (count x) s t) := by
  induction t using Ordinal.limitRecOn generalizing y with
  | H₁ =>
    have e := extends_antisymm r.pre (shorter_of_common (extends_refl y) r.pre
      (by rw [r.size,add_zero]))
    simpa [block,e] using run_zero (Phi a y) s
  | H₂ i ih =>
    obtain ⟨z,p,q⟩ := r.take (le_succ i)
    rw [r.last p q]
    have b := (ih p).join (law.step z s)
    rw [p.count_eq] at b
    cases s
    · simpa [block,width,Ordinal.mul_succ] using b
    simp only [block,width,if_true,← add_assoc] at b
    simp only [block,if_true,if_neg (Ordinal.succ_ne_zero _),Ordinal.add_succ]
    rw [absorb (show (if i = 0 then 0 else phi a (count x+i)) <
        phi a (count x+i+1) by
          split
          · exact pos _ _
          exact (phi_normal a).strictMono (lt_succ _))] at b
    exact b
  | H₃ i l ih =>
    choose v hv using fun k : Set.Iio i => r.take k.property.le
    have u : UnionAt v y := by
      constructor
      · intro k
        refine prior_iff.mpr ⟨(hv k).2,?_⟩
        rw [(hv k).1.size,r.size]
        exact add_lt_add_left k.property _
      intro j g
      rw [r.size,(isNormal_add_right (length x)).apply_of_isLimit l] at g
      obtain ⟨k,hk⟩ := Ordinal.lt_iSup.mp g
      exact ⟨k,by rw [(hv k).1.size]; exact hk⟩
    have w := law.cont l u
    have e := fun k => ih _ k.property (hv k).1
    letI : Nonempty (Set.Iio i) := ⟨⟨0,l.pos⟩⟩
    refine ⟨extends_trans (e ⟨0,l.pos⟩).pre (w.prior _).1,?_,?_⟩
    · rw [w.size,block_limit _ _ l,(isNormal_add_right _).map_iSup]
      exact iSup_congr fun k => (e k).size
    intro k h b
    obtain ⟨j,hj⟩ := w.cofinal _ b
    exact ((w.prior j).1.2 k hj).symm.trans ((e j).read k h hj)

end Dissertation.Phase2.Signs.Stretch
