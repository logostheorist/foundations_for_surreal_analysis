import SurrealAnalysis.NormalForms.Coefficients

/-! Exact support cuts and real-valued coefficients for the sign address.
The scale indexing a term is its simplest positive Archimedean representative. -/
noncomputable section
universe u
namespace Dissertation.B045

def dyadic (r : ℝ) : Prop := ∃ (n : ℕ) (k : ℤ), r * 2^n = (k : ℝ)

theorem dyadic_zero : dyadic 0 := ⟨0,0,by simp⟩
theorem dyadic_add {r s : ℝ} (h : dyadic r) (g : dyadic s) : dyadic (r+s) := by
  obtain ⟨n,k,hk⟩ := h
  obtain ⟨m,j,hj⟩ := g
  refine ⟨n+m,k*2^m+j*2^n,?_⟩
  rw [add_mul,pow_add,← mul_assoc,hk,mul_comm ((2 : ℝ)^n),← mul_assoc s,hj]
  push_cast
  rfl

namespace Ball
theorem same (H : Ball.{u}) {x : Surreal.{u}} (h : H.Simple x) : H.trunc x = x :=
  H.unique h (by rw [sub_self]; exact H.zero)

theorem refine_cut {H K : Ball.{u}} (le : ∀ z, H.mem z → K.mem z) (x : Surreal.{u}) :
    H.trunc (K.trunc x) = K.trunc x :=
  H.same (fun _ g => K.simple x _ (le _ g))

theorem coarsen_cut {H K : Ball.{u}} (le : ∀ z, H.mem z → K.mem z) (x : Surreal.{u}) :
    K.trunc (H.trunc x) = K.trunc x :=
  K.trunc_eq (le _ (H.close x))

theorem conditional_term {H : Ball.{u}} {e : Scale.{u}} (x : Surreal.{u})
    (sm : ∀ t, e.weak.mem t → H.mem t) : Scale.term (H.trunc x) e = 0 := by
  unfold Scale.term
  rw [refine_cut sm,refine_cut (fun t h => sm t (e.incl t h)),sub_self]

theorem retained {H : Ball.{u}} {e : Scale.{u}} (x : Surreal.{u})
    (sm : ∀ t, H.mem t → e.strict.mem t) :
    Scale.term (H.trunc x) e = Scale.term x e := by
  unfold Scale.term
  rw [coarsen_cut sm,coarsen_cut (fun t h => e.incl t (sm t h))]

end Ball
namespace Scale
variable {e d : Scale.{u}} {x : Surreal.{u}}

theorem ext_val (eq : e.val = d.val) : e = d :=
  unique (Dom.of_le (congrArg abs eq).le) (Dom.of_le (congrArg abs eq).symm.le)

theorem weak_coeff (x : Surreal.{u}) (e d : Scale.{u}) :
    coeff (e.weak.trunc x) d = if e.val < d.val then coeff x d else 0 := by
  split
  next h => exact congrArg d.ratio (Ball.retained x (nest h))
  next h =>
    apply not_ne_iff.mp
    rw [nonzero_iff]
    intro ne
    apply ne
    apply Ball.conditional_term
    intro t ht
    exact Dom.trans ht (Dom.of_le (by
      rw [abs_of_pos e.pos,abs_of_pos d.pos]; exact le_of_not_gt h))

theorem strict_coeff (x : Surreal.{u}) (e d : Scale.{u}) :
    coeff (e.strict.trunc x) d = if e.val ≤ d.val then coeff x d else 0 := by
  split
  next h =>
    apply congrArg d.ratio
    apply Ball.retained
    intro t ht a
    apply ht
    exact Dom.trans (Dom.of_le (by
      rw [abs_of_pos e.pos,abs_of_pos d.pos]; exact h)) a
  next h =>
    apply not_ne_iff.mp
    rw [nonzero_iff]
    exact fun ne => ne (Ball.conditional_term x (nest (lt_of_not_ge h)))

theorem term_coeff (x : Surreal.{u}) (e d : Scale.{u}) :
    coeff (term x e) d = if e.val = d.val then coeff x d else 0 := by
  have h := congrFun (coeff_add (term x e) (e.weak.trunc x)) d
  rw [term,sub_add_cancel,Pi.add_apply,weak_coeff,strict_coeff] at h
  unfold term
  rcases lt_trichotomy e.val d.val with l|eq|l
  · rw [if_pos l.le,if_pos l] at h
    rw [if_neg l.ne]
    linarith
  · rw [if_pos eq.le,if_neg (not_lt.mpr eq.ge)] at h
    rw [if_pos eq]
    linarith
  · rw [if_neg (not_le.mpr l),if_neg (not_lt.mpr l.le)] at h
    rw [if_neg l.ne.symm]
    linarith

theorem prefix_before (x : Surreal.{u}) (e : Scale.{u}) :
    (Address.word (e.weak.trunc x)).Prefix (Address.word (e.weak.trunc x + term x e)) := by
  rw [term,add_sub_cancel]
  exact term_prefix e x

theorem prefix_after (x : Surreal.{u}) (e : Scale.{u}) :
    (Address.word (e.weak.trunc x + term x e)).Prefix (Address.word x) := by
  rw [term,add_sub_cancel]
  exact e.strict.trunc_prefix _

theorem self_term (e : Scale.{u}) : term e.val e = e.val := by
  have sm : e.strict.Simple e.val := by
    intro y h
    have small : Dom (y-e.val) e.val := e.incl _ h
    have pos : 0 < y := by
      by_contra! hn
      apply h
      exact Dom.of_le (by rw [abs_of_pos e.pos,abs_of_nonpos (sub_nonpos.mpr (hn.trans e.pos.le))]
                          linarith)
    apply e.first _ pos
    · simpa using small.add (Dom.refl e.val)
    · by_contra g
      have t := e.strict.sub g h
      rw [sub_sub_cancel] at t
      exact t (Dom.refl e.val)
  unfold term
  rw [e.strict.same sm,e.weak.trunc_zero (Dom.refl _),sub_zero]

theorem coeff_one (e : Scale.{u}) : coeff e.val e = 1 := by
  have a := e.lower (Dom.refl _) (k := 1) Nat.one_pos (by simp)
  have b := e.upper (Dom.refl _) (k := 1) Nat.one_pos (by simp)
  rw [coeff,self_term]
  simpa using le_antisymm b a

theorem first_nonzero (hx : x ≠ 0) :
    ∃ e : Scale.{u}, coeff x e ≠ 0 ∧
      (∀ d, e.val < d.val → coeff x d = 0) ∧ (0 < coeff x e ↔ 0 < x) := by
  obtain ⟨e,l,r⟩ := exists_scale hx
  have h : e.weak.trunc x = 0 := e.weak.trunc_zero l
  have he : e ∈ active x := by
    rw [active_iff,h]
    intro he
    have t := e.strict.symm (e.strict.close x)
    rw [he,sub_zero] at t
    exact t r
  refine ⟨e,e.nonzero_iff.mpr he,?_,?_⟩
  · intro d lt
    have t := weak_coeff x e d
    rw [if_pos lt,h] at t
    rw [← t,coeff,term,d.strict.trunc_zero d.strict.zero,
      d.weak.trunc_zero d.weak.zero,sub_zero,ratio_zero]
  · obtain ⟨n,hn⟩ := term_dom he
    rw [abs_of_pos e.pos] at hn
    have pn : 0 < n := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at hn
      exact (not_le_of_gt e.pos) hn
    have pm : (0:ℝ) < n := Nat.cast_pos.mpr pn
    have relation := e.strict.symm (e.strict.close x)
    have a : term x e = e.strict.trunc x := by rw [term,h,sub_zero]
    rw [← a] at relation
    have near : |x - term x e| < |x| :=
      lt_of_not_ge (fun g => relation (r.trans (Dom.of_le g)))
    unfold coeff
    rcases lt_or_gt_of_ne hx with hneg|hpos
    · rw [abs_of_neg hneg] at near
      have u := (abs_lt.mp near).1
      rw [abs_of_neg (by linarith only [u] : term x e < 0),mul_neg] at hn
      have t := e.upper (size_of_term x e) (k := -1) pn (by
        rw [Int.cast_neg,Int.cast_one,neg_mul,one_mul]; linarith only [hn])
      rw [Int.cast_neg,Int.cast_one] at t
      exact iff_of_false (fun p => by linarith only [t,mul_pos pm p]) (not_lt.mpr hneg.le)
    · rw [abs_of_pos hpos] at near
      have u := (abs_lt.mp near).2
      rw [abs_of_pos (by linarith only [u] : 0 < term x e)] at hn
      have t := e.lower (size_of_term x e) (k := 1) pn (by simpa using hn)
      rw [Int.cast_one] at t
      exact iff_of_true (pos_of_mul_pos_right (zero_lt_one.trans_le t) pm.le) hpos

end Scale
end Dissertation.B045
