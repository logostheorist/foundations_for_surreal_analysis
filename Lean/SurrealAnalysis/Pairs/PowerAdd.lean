import SurrealAnalysis.Pairs.ExponentValue

noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045 Dissertation.B045.Address Ordinal
open scoped NaturalOps
open Dissertation.B060 (length length_neg)
variable {e f d : Scale.{u}} {x : Surreal.{u}}

theorem domScale (h : Dom e.val f.val) : e.val ≤ f.val :=
  le_of_not_gt fun l => Scale.smaller l h

def lower (e f d : Scale.{u}) := ∃ g : Scale.{u}, length g.val < length e.val ∧
    g.val < e.val ∧ d.val ≤ g.val*f.val
def upper (e f d : Scale.{u}) := ∃ g : Scale.{u}, length g.val < length e.val ∧
    e.val < g.val ∧ g.val*f.val ≤ d.val

theorem lower_term (s : x < e.val) (l : length x < length e.val)
    (q : d.val ≤ 2*(x*f.val)) : lower e f d := by
  have p : 0 < x := lt_of_not_ge fun t => by
    linarith [mul_nonpos_of_nonpos_of_nonneg t f.pos.le,d.pos]
  obtain ⟨g,u,v⟩ := Scale.exists_scale p.ne'
  have r := (g.first _ p u v).trans_lt l
  have h : Dom d.val (x*f.val) := ⟨2,by
    rw [abs_of_pos d.pos,abs_of_pos (mul_pos p f.pos)]; norm_num; exact q⟩
  exact ⟨g,r,lt_of_not_ge (fun t => l.not_le (e.first _ p (posDom p.le s.le)
    ((posDom e.pos.le t).trans v))),domScale (f := scaleProduct g f)
      (h.trans (times u (Dom.refl _)))⟩

theorem lower_cut (h : d.val < e.val*f.val) (m : Minimal d.val (e.val*f.val) d.val) :
    lower e f d ∨ lower f e d := by
  obtain ⟨a,b,ha,hb,w,⟨s,r⟩|⟨s,r⟩⟩ := lower_product h m
  · rcases le_total a 0 with u|u
    · right; apply lower_term r hb
      linarith [mul_nonpos_of_nonpos_of_nonneg u (sub_nonneg.mpr r.le),d.pos]
    rcases le_total b 0 with v|v
    · left; apply lower_term s ha
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.le) v,d.pos]
    rcases le_total (a*f.val) (b*e.val) with t|t
    · right; apply lower_term r hb; linarith [mul_nonneg u v]
    · left; apply lower_term s ha; linarith [mul_nonneg u v]
  · have left := lt_of_not_ge (fun q : a-e.val ≤ e.val =>
      hugeUpper ha s (posDom (sub_nonneg.mpr s.le) q))
    have right := lt_of_not_ge (fun q : b-f.val ≤ f.val =>
      hugeUpper hb r (posDom (sub_nonneg.mpr r.le) q))
    exfalso
    linarith [mul_lt_mul_of_pos_right left f.pos,
      mul_lt_mul_of_pos_left right (e.pos.trans left),d.pos]

theorem upper_term (s : e.val < x) (l : length x < length e.val)
    (q : Dom ((x-e.val)*f.val) d.val) : upper e f d := by
  have p := e.pos.trans s
  obtain ⟨g,u,v⟩ := Scale.exists_scale p.ne'
  have r := (g.first _ p u v).trans_lt l
  have k : e.val ≤ x-e.val := le_of_not_gt fun t =>
    hugeUpper l s (posDom (sub_nonneg.mpr s.le) t.le)
  have t := (Dom.refl (x-e.val)).add (posDom e.pos.le k)
  rw [sub_add_cancel] at t
  exact ⟨g,r,lt_of_not_ge (fun h => l.not_le (e.first _ p (u.trans (posDom g.pos.le h))
    (posDom e.pos.le s.le))),domScale (e := scaleProduct g f)
      ((times (v.trans t) (Dom.refl _)).trans q)⟩

theorem upper_cut (h : e.val*f.val < d.val) (m : Minimal (e.val*f.val) d.val d.val) :
    upper e f d ∨ upper f e d := by
  have z := reverse m
  rw [← neg_mul] at z
  obtain ⟨a,b,ha,hb,w,v⟩ := lower_product (by rw [neg_mul]; exact neg_lt_neg h) z
  rw [length_neg] at ha
  have da : length (-a) < length e.val := by rw [length_neg]; exact ha
  rcases v with ⟨s,r⟩|⟨s,r⟩
  · have q : e.val < -a := lt_neg.mpr s
    exact .inl (upper_term q da ((times (Dom.refl _) (lowerGap hb r)).trans
      (posDom (mul_pos (sub_pos.mpr q) (sub_pos.mpr r)).le (by linarith [mul_pos e.pos f.pos]))))
  · have q : -a < e.val := neg_lt.mpr s
    exact .inr (upper_term r hb ((times (Dom.refl _) (lowerGap da q)).trans
      (posDom (mul_pos (sub_pos.mpr r) (sub_pos.mpr q)).le (by linarith [mul_pos e.pos f.pos]))))

def agrees (e f : Scale.{u}) := power (scaleProduct e f) = power e + power f

theorem power_add (e f : Scale.{u}) : power (scaleProduct e f) = power e + power f := by
  generalize hm : length e.val ♯ length f.val = m
  induction m using Ordinal.induction generalizing e f with
  | h m ih =>
    have left : ∀ g : Scale.{u}, length g.val < length e.val → agrees g f :=
      fun g l => ih _ ((nadd_lt_nadd_right l _).trans_eq hm) g f rfl
    have right : ∀ g : Scale.{u}, length g.val < length f.val → agrees g e := by
      intro g l
      unfold agrees
      rw [show scaleProduct g e = scaleProduct e g from Scale.ext_val (mul_comm _ _),
        ih _ ((nadd_lt_nadd_left l _).trans_eq hm) e g rfl,add_comm]
    obtain ⟨s,hs⟩ := onto (power e + power f)
    let p := scaleProduct e f
    have lo : ∀ d : Scale.{u}, d.val < p.val → Minimal d.val p.val d.val →
        power d < power e + power f := by
      intro d l h
      rcases lower_cut l h with ⟨g,t,r,q⟩|⟨g,t,r,q⟩
      · exact ((power_le (f := scaleProduct g f)).mpr q).trans_lt
          ((show power (scaleProduct g f) = _ from left g t).trans_lt
            (add_lt_add_right (power_lt.mpr r) _))
      · rw [add_comm]
        exact ((power_le (f := scaleProduct g e)).mpr q).trans_lt
          ((show power (scaleProduct g e) = _ from right g t).trans_lt
            (add_lt_add_right (power_lt.mpr r) _))
    have hi : ∀ d : Scale.{u}, p.val < d.val → Minimal p.val d.val d.val →
        power e + power f < power d := by
      intro d l h
      rcases upper_cut l h with ⟨g,t,r,q⟩|⟨g,t,r,q⟩
      · exact lt_of_lt_of_le (add_lt_add_right (power_lt.mpr r) _)
          ((show power (scaleProduct g f) = _ from left g t).symm.le.trans
            ((power_le (e := scaleProduct g f)).mpr q))
      · rw [add_comm]
        exact lt_of_lt_of_le (add_lt_add_right (power_lt.mpr r) _)
          ((show power (scaleProduct g e) = _ from right g t).symm.le.trans
            ((power_le (e := scaleProduct g e)).mpr q))
    change power p = _
    rcases le_total p.val s.val with l|l
    · obtain ⟨d,h⟩ := Scale.interval_scale l
      have eq : p.val = d.val := h.1.eq_or_lt.resolve_right fun t =>
        (hi d t ⟨h.1,le_rfl,fun _ a b => h.2.2 _ a (b.trans h.2.1)⟩).not_le
          ((power_le.mpr h.2.1).trans_eq hs)
      rw [← Scale.ext_val eq] at h
      have u := lift_prefix (min_prefix (.inl ⟨le_rfl,h.2.1,fun _ a b => h.2.2 _ a b⟩))
      rw [← hs]
      refine (power_le.mpr l).eq_or_lt.resolve_right fun t => ?_
      have z := min_left u t.le
      rw [hs] at t z
      rcases below_add t z with ⟨x,hx,q,k⟩|⟨x,hx,q,k⟩
      · obtain ⟨g,r,v,w⟩ := lower_power q hx
        have u := (power_lt (e := scaleProduct g f) (f := p)).mpr
          (mul_lt_mul_of_pos_right w f.pos)
        unfold agrees at left; rw [left g r] at u
        exact u.not_le (k.trans (add_le_add_right v _))
      · obtain ⟨g,r,v,w⟩ := lower_power q hx
        have u := (power_lt (e := scaleProduct g e) (f := p)).mpr
          (by change g.val * e.val < e.val * f.val; rw [mul_comm]; exact mul_lt_mul_of_pos_left w e.pos)
        unfold agrees at right; rw [right g r,add_comm] at u
        exact u.not_le (k.trans (add_le_add_left v _))
    · obtain ⟨d,h⟩ := Scale.interval_scale l
      have eq : d.val = p.val := h.2.1.eq_or_lt.resolve_right fun t =>
        (lo d t ⟨le_rfl,h.2.1,fun _ a b => h.2.2 _ (h.1.trans a) b⟩).not_le
          (hs.symm.le.trans (power_le.mpr h.1))
      rw [Scale.ext_val eq] at h
      have u := lift_prefix (min_prefix (.inr ⟨h.1,le_rfl,fun _ a b => h.2.2 _ a b⟩))
      rw [← hs]
      symm
      refine (power_le.mpr l).eq_or_lt.resolve_right fun t => ?_
      have z := reverse (min_right u t.le)
      rw [hs] at t z
      rw [neg_add] at z
      rcases below_add (by rw [← neg_add]; exact neg_lt_neg t) z with
        ⟨x,hx,q,k⟩|⟨x,hx,q,k⟩
      · obtain ⟨g,r,v,w⟩ := upper_power (lt_neg.mpr q) (by rw [length_neg] at hx ⊢; exact hx)
        have j := (power_lt (e := p) (f := scaleProduct g f)).mpr
          (mul_lt_mul_of_pos_right w f.pos)
        unfold agrees at left; rw [left g r] at j
        linarith
      · obtain ⟨g,r,v,w⟩ := upper_power (lt_neg.mpr q) (by rw [length_neg] at hx ⊢; exact hx)
        have j := (power_lt (e := p) (f := scaleProduct g e)).mpr
          (by change e.val * f.val < g.val * e.val; rw [mul_comm g.val]; exact mul_lt_mul_of_pos_left w e.pos)
        unfold agrees at right; rw [right g r] at j
        linarith
end Dissertation.B047
