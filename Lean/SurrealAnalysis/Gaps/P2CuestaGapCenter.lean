import SurrealAnalysis.Gaps.P2CuestaTypeI

/-! A scale is determined if one bracket has width bounded by a
natural multiple of it. Completeness of the ordinary reals supplies
the coefficient even at a last determined scale. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff active)
variable {G : Sides.{u}} {e d : Scale.{u}} {l r x y : Surreal.{u}}

def Determined (G : Sides.{u}) (e : Scale.{u}) :=
  ∃ l ∈ G.L, ∃ r ∈ G.R, e.weak.mem (l-r)

theorem Determined.up (h : Determined G e) (v : e.val ≤ d.val) : Determined G d := by
  obtain ⟨a,p,b,q,w⟩ := h
  exact ⟨a,p,b,q,Dom.trans w (posDom e.pos.le v)⟩

def Center (G : Sides.{u}) (e : Scale.{u}) (x : Surreal.{u}) :=
  ∀ y, ¬ e.strict.mem (y-x) → (y < x → y ∈ G.L) ∧ (x < y → y ∈ G.R)

theorem Center.up (h : Center G e x) (v : e.val ≤ d.val) : Center G d x :=
  fun y k => h y (fun t => k (fun p => t ((posDom e.pos.le v).trans p)))

theorem Center.move (h : Center G e x) (w : e.strict.mem (y-x)) : Center G e y := by
  intro z k
  have t := h z (fun l => k (e.strict.trans l (e.strict.symm w)))
  constructor
  · intro l
    apply t.1
    exact lt_of_not_ge fun u => k (e.strict.interval (e.strict.symm w) u l.le)
  · intro l
    apply t.2
    exact lt_of_not_ge fun u => k (e.strict.symm (e.strict.trans w
      (e.strict.symm (e.strict.interval w l.le u))))

theorem Center.unique_right (g : SectionGap G) (h : Center G e x) (k : Center G e y)
    (v : x ≤ y) : e.strict.mem (y-x) := by
  rcases v.eq_or_lt with i|i
  · rw [i,sub_self]; exact e.strict.zero
  let m := (x+y)/2
  have p : x < m := by unfold m; linarith
  have q : m < y := by unfold m; linarith
  by_contra bad
  have d : ¬ e.strict.mem (m-x) := by
    intro w
    apply bad
    rw [show y-x = (m-x)+(m-x) by unfold m; ring]
    exact e.strict.add w w
  have a := (h _ d).2 p
  have b := (k m (by
    rw [show m-y = -(m-x) by unfold m; ring]
    exact fun w => d (by simpa only [neg_neg] using e.strict.neg w))).1 q
  exact (g.1 _ b _ a).false

theorem Center.unique (g : SectionGap G) (h : Center G e x) (k : Center G e y) :
    e.strict.mem (y-x) := by
  rcases le_total x y with l|l
  · exact h.unique_right g k l
  exact e.strict.symm (k.unique_right g h l)

theorem strict_mem_iff :
    e.strict.mem (x-y) ↔ ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = coeff y d := by
  constructor
  · intro h d l
    exact close_coeff (fun p => h ((posDom e.pos.le l).trans p))
  · intro h
    have a : e.strict.trunc x = e.strict.trunc y := by
      apply Scale.coeff_injective
      funext d
      rw [Scale.strict_coeff,Scale.strict_coeff]
      split
      next l => rw [h d l]
      · rfl
    have p := e.strict.symm (e.strict.close x)
    rw [a] at p
    exact e.strict.trans p (e.strict.close y)

theorem strict_of_equal (h : Above e x y) (k : coeff x e = coeff y e) : e.strict.mem (x-y) :=
  strict_mem_iff.mpr fun d l => l.eq_or_lt.elim (fun v => (Scale.ext_val v) ▸ k) (h d)

def putAt (l : Surreal.{u}) (e : Scale.{u}) (a : ℝ) :=
  e.weak.trunc l + NormalForm.pure e a

theorem put_coeff (l : Surreal.{u}) (e : Scale.{u}) (a : ℝ) :
    coeff (putAt l e a) e = a := by
  rw [putAt,Scale.coeff_add,Pi.add_apply,Scale.weak_coeff,if_neg (lt_irrefl _),
    pure_coeff,if_pos rfl,zero_add]

theorem put_above (l : Surreal.{u}) (e : Scale.{u}) (a : ℝ) : Above e (putAt l e a) l := by
  intro d h
  rw [putAt,Scale.coeff_add,Pi.add_apply,Scale.weak_coeff,if_pos h,
    pure_coeff,if_neg h.ne,add_zero]

theorem center_exists (g : SectionGap G) (h : Determined G e) : ∃ x, Center G e x := by
  obtain ⟨l,p,r,q,u⟩ := h
  let B := {a : ℝ | putAt l e a ∈ G.L}
  have v (a : ℝ) (y) (k : Above e l y) : Above e (putAt l e a) y :=
    fun d t => (put_above l e a d t).trans (k d t)
  have b : B.Nonempty := by
    refine ⟨coeff l e - 1,g.lower p (compare_coeff (put_above l e _) ?_).le⟩
    rw [put_coeff]; exact sub_lt_self _ zero_lt_one
  have z : BddAbove B := by
    refine ⟨coeff r e,fun a ha => ?_⟩
    have f := monotone_coeff (v a r (above_mem.mpr u)) (g.1 _ ha _ q).le
    rwa [put_coeff] at f
  let x := putAt l e (sSup B)
  have w : Above e x l := put_above _ _ _
  have d : Above e x r := v _ _ (above_mem.mpr u)
  have m : coeff x e = sSup B := put_coeff _ _ _
  refine ⟨x,fun y k => ?_⟩
  constructor
  · intro t
    rcases le_total y l with j|j
    · exact g.lower p j
    have a := above_interval (show Above e l x from fun _ r => (w _ r).symm) j t.le
    have n := (monotone_coeff a t.le).lt_of_ne fun ne => k (strict_of_equal a ne)
    obtain ⟨s,hs,lt⟩ := exists_lt_of_lt_csSup b (n.trans_eq m)
    have c : Above e y (putAt l e s) := fun _ j =>
      (a _ j).trans ((w _ j).trans (put_above _ _ _ _ j).symm)
    exact g.lower hs (compare_coeff c (by rw [put_coeff]; exact lt)).le
  · intro t
    rcases le_total r y with j|j
    · exact g.upper q j
    have a := above_interval d t.le j
    have i : Above e x y := fun _ j => (d _ j).trans (a _ j).symm
    have n := (monotone_coeff i t.le).lt_of_ne fun ne =>
      k (e.strict.symm (strict_of_equal i ne))
    obtain ⟨s,lt,gt⟩ := exists_between (m.symm.trans_lt n)
    have c : Above e (putAt l e s) y :=
      fun _ j => (v s r (above_mem.mpr u) _ j).trans (a _ j).symm
    have r' := (g.2 (putAt l e s)).resolve_left (fun h => lt.not_le (le_csSup z h))
    exact g.upper r' (compare_coeff c (by rw [put_coeff]; exact gt)).le

end Dissertation.Phase2.Cuesta
