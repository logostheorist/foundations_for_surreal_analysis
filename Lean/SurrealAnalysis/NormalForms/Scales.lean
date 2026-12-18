import SurrealAnalysis.NormalForms.Truncation

/-! Coefficients represented by their scaled terms. For a positive simplest
representative e of an Archimedean class, the e-term is the difference
between truncating just after and just before that class. -/

noncomputable section
universe u
namespace Dissertation.B045
open Ordinal
open Dissertation.B060 (length length_zero)
open Address

def Dom (x y : Surreal.{u}) := ∃ n : ℕ, |x| ≤ n * |y|

namespace Dom
variable {x y z : Surreal.{u}}
theorem of_le (h : |x| ≤ |y|) : Dom x y :=
  ⟨1,by simpa using h⟩
theorem refl (x : Surreal.{u}) : Dom x x := of_le le_rfl
theorem zero (x : Surreal.{u}) : Dom 0 x := of_le (by simp)
theorem trans (h : Dom x y) (g : Dom y z) : Dom x z := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨m*n,by rw [Nat.cast_mul,mul_assoc]; exact hm.trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m))⟩
theorem add (h : Dom x z) (g : Dom y z) : Dom (x+y) z := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨m+n,by rw [Nat.cast_add,add_mul]; exact (abs_add _ _).trans (add_le_add hm hn)⟩
theorem total (x y : Surreal.{u}) : Dom x y ∨ Dom y x :=
  (le_total |x| |y|).imp of_le of_le

theorem nonzero (h : ¬ Dom x y) : 0 < |x| := (abs_nonneg y).trans_lt
  (lt_of_not_ge (fun e => h (of_le e)))
end Dom

structure Scale where
  val : Surreal.{u}
  pos : 0 < val
  first : ∀ t, 0 < t → Dom t val → Dom val t → length val ≤ length t

namespace Scale
variable {x y z : Surreal.{u}} {e f : Scale.{u}}

theorem exists_scale (hx : x ≠ 0) : ∃ e : Scale.{u}, Dom x e.val ∧ Dom e.val x := by
  let s := {y | 0 < y ∧ Dom y x ∧ Dom x y}
  have a : Dom |x| x := Dom.of_le (abs_abs x).le
  have b : Dom x |x| := Dom.of_le (abs_abs x).symm.le
  have hn : (length '' s).Nonempty := ⟨_,|x|,⟨abs_pos.mpr hx,a,b⟩,rfl⟩
  obtain ⟨m,⟨hm,l,r⟩,h⟩ := csInf_mem hn
  refine ⟨⟨m,hm,?first⟩,r,l⟩
  case first =>
    exact fun t ht h₁ h₂ => h.trans_le (csInf_le' (s := length '' s)
      ⟨t,⟨ht,h₁.trans l,r.trans h₂⟩,rfl⟩)

theorem unique (l : Dom e.val f.val) (r : Dom f.val e.val) : e = f := by
  have eq : length e.val = length f.val :=
    (e.first _ f.pos r l).antisymm (f.first _ e.pos l r)
  have aux (a b : Scale.{u}) (lt : a.val < b.val) (d : Dom b.val a.val)
      (he : length a.val = length b.val) : False := by
    obtain ⟨t,u,v,w⟩ := earlier_between lt he
    have p := a.pos.trans u
    exact (not_le_of_gt w) (a.first t p
      ((Dom.of_le (by rw [abs_of_pos p, abs_of_pos b.pos]; exact v.le)).trans d)
      (Dom.of_le (by rw [abs_of_pos p,abs_of_pos a.pos]; exact u.le)))
  rcases lt_trichotomy e.val f.val with lt|h|lt
  · exact (aux e f lt r eq).elim
  · cases e; cases f; congr
  · exact (aux f e lt l eq.symm).elim

theorem smaller (h : e.val < f.val) : ¬ Dom f.val e.val := by
  intro g
  have t := unique (Dom.of_le (x := e.val) (y := f.val) (by
    rw [abs_of_pos e.pos,abs_of_pos f.pos]; exact h.le)) g
  exact h.ne (congrArg Scale.val t)

def weak (e : Scale.{u}) : Ball.{u} where
  mem x := Dom x e.val
  zero := Dom.zero _
  smaller h g := (Dom.of_le h).trans g
  add := Dom.add

def strict (e : Scale.{u}) : Ball.{u} where
  mem x := ¬ Dom e.val x
  zero := by
    rintro ⟨n,h⟩
    rw [abs_zero,mul_zero,abs_of_pos e.pos] at h
    exact (not_le_of_gt e.pos) h
  smaller h g l := g (l.trans (Dom.of_le h))
  add {x y} h g l := by
    rcases Dom.total x y with a|a
    · exact g (l.trans (a.add (Dom.refl _)))
    · exact h (l.trans ((Dom.refl _).add a))

theorem incl (e : Scale.{u}) (x) (h : e.strict.mem x) : e.weak.mem x :=
  (Dom.total _ _).resolve_right h

theorem nest (h : e.val < f.val) (x) (g : e.weak.mem x) : f.strict.mem x :=
  fun l => smaller h (l.trans g)

def term (x : Surreal.{u}) (e : Scale.{u}) := e.strict.trunc x - e.weak.trunc x
def active (x : Surreal.{u}) := {e : Scale.{u} | term x e ≠ 0}

theorem term_add (x y : Surreal.{u}) : term (x+y) = term x + term y := by
  funext e
  simp only [term,Ball.trunc_add,Pi.add_apply,add_sub_add_comm]

theorem size_of_term (x : Surreal.{u}) (e : Scale.{u}) : Dom (term x e) e.val :=
  e.weak.trans (e.incl _ (e.strict.close x)) (e.weak.symm (e.weak.close x))

theorem pure (x : Surreal.{u}) (e : Scale.{u}) : e.strict.Simple (term x e) := by
  rw [term,sub_eq_add_neg]
  exact e.strict.simple_sum (e.strict.simple x)
    (e.strict.simple_neg (fun _ h => e.weak.simple x _ (e.incl _ h)))

theorem eq_zero_of_small (h : e.strict.mem (term x e)) : term x e = 0 := by
  have a := e.strict.unique (pure x e) (show e.strict.mem (term x e - term x e) by
    rw [_root_.sub_self]; exact e.strict.zero)
  exact a.symm.trans (e.strict.trunc_zero h)

theorem active_iff : e ∈ active x ↔ e.strict.trunc x ≠ e.weak.trunc x :=
  not_congr sub_eq_zero

theorem term_dom (h : e ∈ active x) : Dom e.val (term x e) :=
  by_contra fun g => h (eq_zero_of_small g)

theorem term_prefix (e : Scale.{u}) (x : Surreal.{u}) :
    (word (e.weak.trunc x)).Prefix (word (e.strict.trunc x)) :=
  e.strict.nested e.incl x

theorem grows (h : e ∈ active x) : length (e.weak.trunc x) < length (e.strict.trunc x) := by
  apply lt_of_le_of_ne (term_prefix e x).1
  intro eq
  exact (active_iff.mp h) (prefix_unique (e.strict.trunc_prefix x)
    (e.weak.trunc_prefix x) eq.symm)

theorem ordered (h : e.val < f.val) (x : Surreal.{u}) :
    length (f.strict.trunc x) ≤ length (e.weak.trunc x) :=
  (e.weak.nested (nest h) x).1

theorem separation (hx : x ≠ 0) : (active x).Nonempty := by
  obtain ⟨e,l,r⟩ := exists_scale hx
  refine ⟨e,active_iff.mpr ?_⟩
  rw [e.weak.trunc_zero l]
  intro h
  have u := e.strict.symm (e.strict.close x)
  rw [h,_root_.sub_zero] at u
  exact u r

theorem injective : Function.Injective term.{u} := by
  intro x y h
  by_contra ne
  obtain ⟨e,he⟩ := separation (sub_ne_zero.mpr ne)
  have v := term_add (x-y) y
  rw [sub_add_cancel,h] at v
  exact he (congrFun (add_right_cancel (v.symm.trans (zero_add _).symm)) e)

theorem ordered_support (x : Surreal.{u}) {e f : active x} :
    length (e.val.weak.trunc x) < length (f.val.weak.trunc x) ↔ f.val.val < e.val.val := by
  constructor
  · intro hl
    rcases lt_trichotomy f.val.val e.val.val with lt|eq|lt
    · exact lt
    · have he : f.val = e.val :=
        unique (Dom.of_le (congrArg abs eq).le) (Dom.of_le (congrArg abs eq).symm.le)
      exact (hl.ne (congrArg (fun t : Scale => length (t.weak.trunc x)) he.symm)).elim
    · exact (hl.asymm ((grows f.property).trans_le (ordered lt x))).elim
  · exact fun h => (grows e.property).trans_le (ordered h x)

def place (x : Surreal.{u}) (e : active x) : (length x).toType :=
  enumIsoToType _ ⟨length (e.val.weak.trunc x),
    (grows e.property).trans_le (e.val.strict.shorter x)⟩

theorem place_injective (x : Surreal.{u}) : Function.Injective (place x) := by
  intro e f eq
  have h : length (e.val.weak.trunc x) = length (f.val.weak.trunc x) :=
    congrArg Subtype.val ((enumIsoToType _).injective eq)
  have t : e.val.val = f.val.val := le_antisymm
    (le_of_not_gt (fun l => ((ordered_support x).mpr l).ne h))
    (le_of_not_gt (fun l => ((ordered_support x).mpr l).ne h.symm))
  exact Subtype.ext (unique (Dom.of_le (congrArg abs t).le)
    (Dom.of_le (congrArg abs t).symm.le))

theorem small_support (x : Surreal.{u}) : Small.{u} (active x) :=
  small_of_injective (place_injective x)

theorem wf_support (x : Surreal.{u}) :
    WellFounded (fun e f : active x => f.val.val < e.val.val) := by
  have h := InvImage.wf (fun e : active x => length (e.val.weak.trunc x))
    (IsWellFounded.wf (α := Ordinal.{u}) (r := (· < ·)))
  exact Subrelation.wf (fun e => (ordered_support x).mpr e) h

end Scale
end Dissertation.B045
