import SurrealAnalysis.Exponential.P2ExpShift
import SurrealAnalysis.Cuts.P2CuestaConway

/-! Compare the exponential cut for x+y with the two translated cuts. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Dissertation.B025 Cuesta
open scoped Dissertation.Phase2.Cuesta

variable {x y z a : Surreal.{u}}
local notation "E" => candidate

theorem forward_gap (h : PurelyInfinite x) (p : Prior z x) : ¬ Dom (x-z) 1 := by
  simpa only [Dom,abs_sub_comm x z] using pure_gap h p

theorem left_translate (h : PurelyInfinite x) (ih : Earlier x y) (p : Prior z x) :
    Step (E (z+y)) (E x*E y) ((x+y)-(z+y)) := by
  rw [add_sub_add_right_eq_sub]
  exact ((step_exp p.2).scale (exponential.1 y)).move (forward_gap h p)
    (mul_pos (exponential.1 z) (exponential.1 y)) (exponential.1 _) (ih.compare p).1

theorem right_translate (h : PurelyInfinite x) (ih : Earlier x y) (p : Prior z x) :
    Step (E x*E y) (E (z+y)) ((z+y)-(x+y)) := by
  rw [add_sub_add_right_eq_sub]
  exact ((step_exp p.2.symm).scale (exponential.1 y)).raise (pure_gap h p)
    (mul_pos (exponential.1 x) (exponential.1 y))
    (mul_pos (exponential.1 z) (exponential.1 y)) (exponential.1 _) (ih.compare p).2

abbrev expSides (x : Surreal.{u}) := sides candidate x (canonical x)

theorem left_twice (h : PurelyInfinite x) (ih : Earlier x y) (m : a ∈ (expSides x).L) :
    0 ≤ a ∧ 2*(a*E y) < E (x+y) := by
  rcases m with rfl|⟨z,k,w,u,rfl⟩
  · exact ⟨le_rfl,by simpa using exponential.1 (x+y)⟩
  have p := option_iff.mp k
  have g := forward_gap h p
  have t := step_exp (show z+y ≠ x+y from fun e => p.2 (add_right_cancel e))
  rw [add_sub_add_right_eq_sub] at t
  have b := t.move g (exponential.1 _) (mul_pos (exponential.1 z) (exponential.1 y))
    (ih.compare p).2
  rw [mul_right_comm (E z) w]
  exact ⟨(mul_pos (exponential.1 _) u.1).le,b.double g
    (mul_pos (exponential.1 _) (exponential.1 _)) u⟩

theorem right_twice (h : PurelyInfinite x) (ih : Earlier x y) (m : a ∈ (expSides x).R) :
    2*E (x+y) < a*E y := by
  obtain ⟨z,k,w,u,rfl⟩ := m
  have p := option_iff.mp k
  have g := pure_gap h p
  have t := step_exp (show x+y ≠ z+y from fun e => p.2.symm (add_right_cancel e))
  rw [add_sub_add_right_eq_sub] at t
  have b := t.raise g (exponential.1 _) (exponential.1 _)
    (mul_pos (exponential.1 z) (exponential.1 y)) (ih.compare p).1
  rw [div_mul_eq_mul_div,lt_div_iff₀ u.1,mul_assoc]
  exact b.double g (exponential.1 _) u

theorem sum_separates (hx : PurelyInfinite x) (hy : PurelyInfinite y)
    (i : Earlier x y) (j : Earlier y x) :
    Extends (E (x+y)) (E x * E y) := by
  have p := Arithmetic.sum_uniform (canonical_presents x) (canonical_presents y)
  obtain ⟨xl,xr⟩ := canonical_sets x
  obtain ⟨yl,yr⟩ := canonical_sets y
  have l : Small.{u} (Arithmetic.sum (canonical x) (canonical y) x y).L := by
    dsimp [Arithmetic.sum]
    exact small_union _ _
  have r : Small.{u} (Arithmetic.sum (canonical x) (canonical y) x y).R := by
    dsimp [Arithmetic.sum]
    exact small_union _ _
  have e := solution _ _ p l r
  rw [← sides_eq p] at e
  apply simplest e
  have both (z) (hz : z ∈ (Arithmetic.sum (canonical x) (canonical y) x y).L ∪
      (Arithmetic.sum (canonical x) (canonical y) x y).R) :
      Step (E z) (E x*E y) (x+y-z) ∧ Step (E x*E y) (E z) (z-(x+y)) := by
    rcases hz with (⟨a,h,rfl⟩|⟨a,h,rfl⟩)|(⟨a,h,rfl⟩|⟨a,h,rfl⟩)
    · exact ⟨left_translate hx i h.1,right_translate hx i h.1⟩
    · dsimp only
      rw [add_comm x a,add_comm x y,mul_comm]
      exact ⟨left_translate hy j h.1,right_translate hy j h.1⟩
    · exact ⟨left_translate hx i h.1,right_translate hx i h.1⟩
    · dsimp only
      rw [add_comm x a,add_comm x y,mul_comm]
      exact ⟨left_translate hy j h.1,right_translate hy j h.1⟩
  constructor
  · rintro _ (rfl|⟨z,k,w,m,rfl⟩)
    · exact mul_pos (exponential.1 _) (exponential.1 _)
    exact (both z k).1 w m
  rintro _ ⟨z,k,w,m,rfl⟩
  exact (lt_div_iff₀ m.1).mpr ((both z k).2 w m)

end Dissertation.Phase2.Compounds.Exponential
