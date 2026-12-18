import SurrealAnalysis.Pairs.ScaleProduct
import SurrealAnalysis.Pairs.NaturalProduct

/-! Recover the support of a product without assuming Hahn multiplication.
A shorter weak truncation forces a rectangle of small residuals. If their
leading product is strictly smaller than the requested scale, discard that
rectangle and induct on the other three (shorter) products. -/
noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045 Ordinal
open scoped NaturalOps
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {e f : Scale.{u}}

theorem active_weak (h : f ∈ Scale.active (e.weak.trunc x)) : f ∈ Scale.active x := by
  rw [← Scale.nonzero_iff,Scale.weak_coeff] at h
  split at h
  · exact f.nonzero_iff.mp h
  · exact (h rfl).elim

theorem active_small (h : length y < length x) :
    ∃ e ∈ Scale.active x, Dom e.val (x-y) := by
  obtain ⟨d,u,v⟩ := Scale.exists_scale (sub_ne_zero.mpr
    (fun eq : x = y => h.ne (congrArg length eq.symm)))
  have q : d.weak.trunc x ≠ x := by
    have l := d.weak.shorter y
    rw [← d.weak.trunc_eq (show d.weak.mem (x-y) from u)] at l
    exact fun g => h.not_le (g ▸ l)
  obtain ⟨e,he⟩ := Scale.separation (sub_ne_zero.mpr q)
  have t := congrFun (Scale.coeff_add (d.weak.trunc x-x) x) e
  rw [sub_add_cancel,Pi.add_apply,Scale.weak_coeff] at t
  have nz := e.nonzero_iff.mpr he
  split at t
  · exact (nz (by linarith)).elim
  next l =>
    refine ⟨e,e.nonzero_iff.mp (fun ne => nz (by linarith)),?_⟩
    exact (posDom e.pos.le (le_of_not_gt l)).trans v

theorem small_pair (h : e ∈ Scale.active (x*y)) :
    ∃ a ∈ Scale.active x, ∃ b ∈ Scale.active y, a.val*b.val ≤ e.val := by
  obtain ⟨s,t,hs,ht,l⟩ := product_distance
    ((Scale.grows h).trans_le (e.strict.shorter (x*y)))
  obtain ⟨a,ha,da⟩ := active_small hs
  obtain ⟨b,hb,db⟩ := active_small ht
  have d : Dom (a.val*b.val) e.val := (times da db).trans
    ((Dom.of_le (by rw [abs_mul]; exact l)).trans
      (show Dom (x*y-e.weak.trunc (x*y)) e.val from e.weak.symm (e.weak.close _)))
  exact ⟨a,ha,b,hb,le_of_not_gt fun g =>
    Scale.smaller (e := e) (f := scaleProduct a b) g d⟩

theorem coeff_tiny {z : Surreal.{u}} (h : e.strict.mem z) : Scale.coeff z e = 0 := by
  rw [Scale.coeff,Scale.term,e.strict.trunc_zero h,e.weak.trunc_zero (e.incl _ h),
    _root_.sub_self,Scale.ratio_zero]

theorem triangle (h : e ∈ Scale.active (x*y)) (a b : Scale.{u})
    (l : a.val*b.val < e.val) :
    e ∈ Scale.active (a.weak.trunc x*y) ∨ e ∈ Scale.active (x*b.weak.trunc y) ∨
    e ∈ Scale.active (a.weak.trunc x*b.weak.trunc y) := by
  have d := times (show Dom (x-a.weak.trunc x) a.val from a.weak.symm (a.weak.close x))
    (show Dom (y-b.weak.trunc y) b.val from b.weak.symm (b.weak.close y))
  have z := coeff_tiny (Scale.nest (e := scaleProduct a b) (f := e) l _ d)
  have eq : x*y+a.weak.trunc x*b.weak.trunc y =
      (x-a.weak.trunc x)*(y-b.weak.trunc y)+(a.weak.trunc x*y+x*b.weak.trunc y) := by ring
  have t := congrFun (congrArg Scale.coeff eq) e
  simp only [Scale.coeff_add,Pi.add_apply,z] at t
  simp only [← Scale.nonzero_iff] at h ⊢
  by_contra! bad
  obtain ⟨u,v,w⟩ := bad
  exact h (by linarith)

theorem product_support (h : e ∈ Scale.active (x*y)) :
    ∃ a ∈ Scale.active x, ∃ b ∈ Scale.active y, a.val*b.val = e.val := by
  generalize hm : length x ♯ length y = m
  induction m using Ordinal.induction generalizing x y with
  | h m ih =>
    obtain ⟨a,ha,b,hb,l⟩ := small_pair h
    rcases l.eq_or_lt with eq|lt
    · exact ⟨a,ha,b,hb,eq⟩
    have u := (Scale.grows ha).trans_le (a.strict.shorter x)
    have v := (Scale.grows hb).trans_le (b.strict.shorter y)
    rcases triangle h a b lt with p|p|p
    · obtain ⟨c,hc,d,hd,g⟩ := ih _ ((nadd_lt_nadd_right u _).trans_eq hm) p rfl
      exact ⟨c,active_weak hc,d,hd,g⟩
    · obtain ⟨c,hc,d,hd,g⟩ := ih _ ((nadd_lt_nadd_left v _).trans_eq hm) p rfl
      exact ⟨c,hc,d,active_weak hd,g⟩
    · obtain ⟨c,hc,d,hd,g⟩ := ih _
        ((nadd_lt_nadd_of_lt_of_le u v.le).trans_eq hm) p rfl
      exact ⟨c,active_weak hc,d,active_weak hd,g⟩

/-- Each active output has a representative in the product of the two scans.
Earlier outputs cannot be weakly later in both coordinates. -/
theorem product_grid (x y : Surreal.{u}) : grid (nu x) (nu y) (nu (x*y)) := by
  have ex : ∀ i : Ordinal.{u}, ∃ p q, i < nu (x*y) →
      p < nu x ∧ q < nu y ∧
      ∃ a ∈ Scale.active x, ∃ b ∈ Scale.active y, ∃ e ∈ Scale.active (x*y),
        (supportScan x).before a = p ∧ (supportScan y).before b = q ∧
        (supportScan (x*y)).before e = i ∧ a.val*b.val = e.val := by
    intro i
    by_cases h : i < nu (x*y)
    · obtain ⟨e,he,r⟩ := (supportScan (x*y)).full i h
      obtain ⟨a,ha,b,hb,t⟩ := product_support he
      exact ⟨_,_,fun _ => ⟨(supportScan x).inside _ ha,(supportScan y).inside _ hb,
        a,ha,b,hb,e,he,rfl,rfl,r,t⟩⟩
    exact ⟨0,0,fun l => (h l).elim⟩
  choose p q hp using ex
  refine ⟨p,q,fun i h => ⟨(hp i h).1,(hp i h).2.1⟩,?_⟩
  intro i j l hj
  obtain ⟨a,ha,b,hb,e,he,pa,qb,re,te⟩ := (hp i (l.trans hj)).2.2
  obtain ⟨c,_,d,_,f,hf,pc,qd,rf,tf⟩ := (hp j hj).2.2
  have lt : f.val < e.val := (supportScan (x*y)).ordered _ he _ hf (by rw [re,rf]; exact l)
  rw [← te,← tf] at lt
  rw [← pa,← pc,← qb,← qd]
  rcases lt_or_ge c.val a.val with u|u
  · exact .inl ((supportScan x).step _ _ ha u)
  exact .inr ((supportScan y).step _ _ hb (show d.val < b.val from
    lt_of_not_ge fun v => lt.not_le (mul_le_mul u v b.pos.le c.pos.le)))

theorem nu_mul (x y : Surreal.{u}) : nu (x*y) ≤ nu x ⨳ nu y :=
  product_bound _ _ _ (product_grid x y)

/-- Theorem 34 with the original three pseudo-absolute-value conditions. -/
theorem certified (x y : Surreal.{u}) :
    (nu x = 0 ↔ x = 0) ∧ nu (x*y) ≤ nu x ⨳ nu y ∧ nu (x+y) ≤ nu x ♯ nu y :=
  ⟨nu_zero_iff x, nu_mul x y, nu_add x y⟩

end Dissertation.B047
