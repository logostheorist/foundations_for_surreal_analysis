import SurrealAnalysis.NormalForms.ScaleTree

noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {d e : Scale.{u}} {i j k : Ordinal.{u}}

def high (x : Surreal.{u}) (k : Ordinal.{u}) :=
  ∀ f ∈ active x, ∀ i < k, f.exponent.sym i = 2

def atLevel (e : Scale.{u}) (k : Ordinal.{u}) :=
  (∀ i < k, e.exponent.sym i = 2) ∧ e.exponent.sym k < 2

theorem high.zero (k : Ordinal.{u}) : high (0:Surreal.{u}) k := by
  intro e h
  exact (h (by rw [term,e.strict.trunc_zero e.strict.zero,e.weak.trunc_zero e.weak.zero,_root_.sub_zero])).elim

theorem high.mono (h : high x j) (l : i ≤ j) : high x i :=
  fun _ g _ r => h _ g _ (r.trans_le l)

theorem high.add (a : high x i) (b : high y i) : high (x+y) i := by
  intro f h
  by_cases g : f ∈ active x
  · exact a _ g
  apply b
  intro k
  exact h (by rw [term_add,Pi.add_apply,not_ne_iff.mp g,k,add_zero])

theorem high.above (a : high x (Order.succ k)) (b : atLevel e k)
    (h : d ∈ active x) : e.val < d.val :=
  exponent_compare.mp ⟨k,fun _ l => (b.1 _ l).trans
    (a d h _ (l.trans (Order.lt_succ _))).symm,
    b.2.trans_eq (a d h _ (Order.lt_succ _)).symm⟩

theorem high.cut (a : high x (Order.succ k)) (b : atLevel e k) : e.weak.trunc x = x := by
  apply coeff_injective
  funext d
  rw [weak_coeff]
  split
  · rfl
  next g => exact (not_ne_iff.mp (fun u => g (a.above b (d.nonzero_iff.mp u)))).symm

theorem pure_unit (e : Scale.{u}) : e.strict.Simple e.val := by
  have h := pure e.val e
  rwa [self_term] at h

structure Appended (x y : Surreal.{u}) (e : Scale.{u}) : Prop where
  mem : e ∈ active y
  start : head y e = x
  stop : e.strict.trunc y = y
  last : unitPoint y e = y
  keep : ∀ i, keepSign y e i

theorem append (a : high x (Order.succ k)) (b : atLevel e k) (u : y = e.val ∨ y = -e.val) :
    Appended x (x+y) e ∧ high (x+y) k := by
  have l : e.weak.mem y := by
    rcases u with rfl|rfl
    · exact Dom.refl _
    · exact e.weak.neg (Dom.refl _)
  have q : e.strict.Simple y := by
    rcases u with rfl|rfl
    · exact pure_unit _
    · exact e.strict.simple_neg (pure_unit _)
  have hx := a.cut b
  have he : head (x+y) e = x := by rw [head,Ball.trunc_add,hx,e.weak.trunc_zero l,add_zero]
  have hs : e.strict.trunc (x+y) = x+y := by
    rw [Ball.trunc_add,e.strict.same q]
    have t := Ball.refine_cut e.incl x
    rw [hx] at t
    rw [t]
  have t : term (x+y) e = y := by
    change e.strict.trunc (x+y)-head (x+y) e = _
    rw [he,hs,add_sub_cancel_left]
  have hy : e ∈ active (x+y) := by
    change term (x+y) e ≠ 0
    rw [t]
    rcases u with rfl|rfl
    · exact e.pos.ne'
    · exact neg_ne_zero.mpr e.pos.ne'
  have f (d) (p : d ∈ active (x+y)) (ne : d ≠ e) : d ∈ active x := by
    have z : term y e = y := by rw [term,e.strict.same q,e.weak.trunc_zero l,_root_.sub_zero]
    have w := term_coeff y e d
    rw [z,if_neg (fun g => ne (ext_val g.symm))] at w
    have r := d.nonzero_iff.mpr p
    rw [coeff_add,Pi.add_apply,w,add_zero] at r
    exact d.nonzero_iff.mp r
  refine ⟨⟨hy,he,hs,?_,?_⟩,?_⟩
  · rw [unitPoint,he,t,orient]
    rcases u with rfl|rfl
    · rw [if_pos e.pos]
    · rw [if_neg (not_lt.mpr (neg_nonpos.mpr e.pos.le))]
  · intro i s
    have ki : k ≤ i := le_of_not_gt fun r => by rw [b.1 _ r] at s; contradiction
    have old (d) (g : earlier (x+y) e d) := a d (f _ g.1
      (fun u => g.2.ne (congrArg val u.symm))) k (Order.lt_succ _)
    constructor
    · rintro ⟨d,h,g⟩
      exact b.2.ne ((g _ ki).trans (old d h))
    · rintro ⟨d,h,_,r⟩
      rcases ki.eq_or_lt with l|l
      · exact (Word.end_at (r.1.trans l.symm)).symm.trans (old d h.1) |> (by decide : (1:ℕ) ≠ 2)
      · exact b.2.ne ((r.2 _ l).symm.trans (old d h.1))
  · intro d h
    by_cases r : d = e
    · rw [r]; exact b.1
    exact (a.mono (Order.le_succ k)) d (f _ h r)

theorem Appended.pref (a : Appended x y e) : (word x).Prefix (word y) := by
  rw [← a.start]
  exact e.weak.trunc_prefix _

theorem Appended.lt (a : Appended x y e) : length x < length y := by
  have t := (starts a.mem).1
  rwa [a.start,a.last] at t

theorem Appended.sign (a : Appended x y e) :
    (word y).sym (length x) = if x < y then 2 else 0 := by
  have t := (starts a.mem).2
  change (word y).sym (length (head y e)) =
    if 0 < e.strict.trunc y - head y e then 2 else 0 at t
  simpa only [a.start,a.stop,sub_pos] using t

end Dissertation.B045.Scale
