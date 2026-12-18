import SurrealAnalysis.Exponential.P2ExpPrecision
import SurrealAnalysis.Exponential.P2ExpTranslate

/-! Relative bounds simultaneously for an exponential and its translate. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.B045 Dissertation.B025 Cuesta
open scoped Dissertation.Phase2.Cuesta
variable {d w A B r g x y z : Surreal.{u}}
local notation "E" => candidate

def Window (A d : Surreal.{u}) :=
  (∀ a ∈ factors d, a < A) ∧ (∀ v ∈ factors (-d), A*v < 1)

theorem window (h : x ≠ z) : Window (E x / E z) (x-z) := by
  constructor
  · intro a m
    rw [lt_div_iff₀ (exponential.1 _),mul_comm]
    exact step_exp h.symm a m
  intro v m
  rw [neg_sub] at m
  rw [div_mul_eq_mul_div,div_lt_iff₀ (exponential.1 _),one_mul]
  exact step_exp h v m

theorem near_ratio (hg : g ≤ 1) (p : 0 < r) {t : Surreal.{u}}
    (l : t < r) (u : r*t < 1) (q : 4*(1-t) < g^2) (ng : 0 ≤ g) :
    2*|r-1| < g^2 := by
  have a : g^2 ≤ 1 := by nlinarith
  have b : r < 2 := by nlinarith only [a,q,u,mul_pos p (show 0 < t-1/2 by linarith)]
  rw [mul_comm,← lt_div_iff₀ (by norm_num : (0:Surreal.{u}) < 2),abs_lt]
  constructor
  · linarith only [q,l,sq_nonneg g]
  nlinarith only [mul_lt_mul_of_pos_left q p,u,mul_le_mul_of_nonneg_right b.le (sq_nonneg g)]

theorem tight (h : d ≠ 0) (b : Bounded |d|) (m : w ∈ factors d)
    (pa : 0 < A) (pb : 0 < B) (s : Window A d) (t : Window B d)
    (e : r = B/A ∨ r = A/B) :
    2*|r-1| < (1-w/A)^2 := by
  obtain ⟨a,u,v,f,j,k⟩ := precision h b m
  have l := s.1 a u
  have n := t.1 a u
  have i := s.2 v f
  have o := t.2 v f
  have gap : (a-w)*v ≤ 1-w/A := by
    have p := mul_lt_mul_of_pos_left i (sub_pos.mpr j)
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ pa]
    linarith only [p,l]
  have g := mul_nonneg (sub_nonneg.mpr j.le) f.1.le
  have q := k.trans_le (pow_le_pow_left g gap 2)
  have ab : A*(a*v) < B := by
    linarith only [mul_lt_mul_of_pos_left i u.1,n]
  have ba : B*(a*v) < A := by
    linarith only [mul_lt_mul_of_pos_left o u.1,l]
  have le := sub_le_self (1:Surreal.{u}) (div_nonneg m.1.le pa.le)
  rcases e with rfl|rfl
  · exact near_ratio le (div_pos pb pa) (by rwa [lt_div_iff₀ pa,mul_comm])
      (by rwa [div_mul_eq_mul_div,div_lt_iff₀ pa,one_mul]) q (g.trans gap)
  exact near_ratio le (div_pos pa pb) (by rwa [lt_div_iff₀ pb,mul_comm])
    (by rwa [div_mul_eq_mul_div,div_lt_iff₀ pb,one_mul]) q (g.trans gap)

def Ratio (x y : Surreal.{u}) := E (x+y) / (E x * E y)
def Previous (x y : Surreal.{u}) := ∀ z, Prior z x → E (z+y) = E z * E y
def Low (r a : Surreal.{u}) :=
  0 ≤ a ∧ a < 1 ∧ ((2*a < r ∧ 2*a < 1) ∨ 2*|r-1| < (1-a)^2)
def High (r b : Surreal.{u}) :=
  1 < b ∧ ((2*r < b ∧ 2 < b) ∨ 2*|r-1| < (1-1/b)^2)

theorem bounded_dom (h : Dom d 1) : Bounded |d| := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,by simpa using h⟩

theorem low_option (i : Previous x y) (m : w ∈ (expSides x).L) :
    Low (Ratio x y) (w/E x) := by
  have px := exponential.1 x
  have py := exponential.1 y
  have ps := exponential.1 (x+y)
  have l := (canonical_good taylor_bounds x).1.1 w m
  refine ⟨div_nonneg ?_ px.le,(div_lt_one px).mpr l,?_⟩
  · rcases m with rfl|⟨z,_,a,h,rfl⟩
    · exact le_rfl
    exact (mul_pos (exponential.1 _) h.1).le
  rcases m with rfl|⟨z,k,a,h,rfl⟩
  · left
    simp only [zero_div,mul_zero]
    exact ⟨by unfold Ratio; exact div_pos ps (mul_pos px py),zero_lt_one⟩
  have p := option_iff.mp k
  have t := i z p
  have n : x+y ≠ z+y := fun e => p.2.symm (add_right_cancel e)
  have pz := exponential.1 z
  by_cases b : Dom (x-z) 1
  · right
    have s := window n
    rw [add_sub_add_right_eq_sub] at s
    have q := tight (sub_ne_zero.mpr p.2.symm) (bounded_dom b) h
      (div_pos px pz) (div_pos ps (exponential.1 _)) (window p.2.symm) s
      (r := Ratio x y) (Or.inl (by unfold Ratio; rw [t]; field_simp; ring))
    rwa [show a / (E x / E z) = E z*a/E x by rw [div_div_eq_mul_div,mul_comm a]] at q
  left
  have s := step_exp n.symm
  rw [add_sub_add_right_eq_sub,t] at s
  have u := s.double b (mul_pos pz py) h
  unfold Ratio
  rw [← mul_div_assoc,div_lt_div_iff px (mul_pos px py),div_lt_one px]
  constructor
  · convert mul_lt_mul_of_pos_right u px using 1; ring
  exact (step_exp p.2).double b pz h

theorem high_option (i : Previous x y) (m : w ∈ (expSides x).R) :
    High (Ratio x y) (w/E x) := by
  have px := exponential.1 x
  have py := exponential.1 y
  have ps := exponential.1 (x+y)
  refine ⟨(one_lt_div px).mpr ((canonical_good taylor_bounds x).1.2 w m),?_⟩
  obtain ⟨z,k,a,h,rfl⟩ := m
  have p := option_iff.mp k
  have t := i z p
  have n : z+y ≠ x+y := fun e => p.2 (add_right_cancel e)
  have pz := exponential.1 z
  have pa := h.1
  by_cases b : Dom (z-x) 1
  · right
    have s := window n
    rw [add_sub_add_right_eq_sub] at s
    have q := tight (sub_ne_zero.mpr p.2) (bounded_dom b) h
      (div_pos pz px) (div_pos (exponential.1 _) ps) (window p.2) s
      (r := Ratio x y) (Or.inr (by unfold Ratio; rw [t]; field_simp; ring))
    rwa [show a / (E z / E x) = 1 / (E z/a/E x) by field_simp] at q
  left
  have s := step_exp n.symm
  rw [add_sub_add_right_eq_sub,t] at s
  have u := s.double b ps h
  unfold Ratio
  rw [← mul_div_assoc]
  constructor
  · rw [div_lt_div_iff (mul_pos px py) px,div_mul_eq_mul_div,lt_div_iff₀ pa]
    linarith only [mul_lt_mul_of_pos_right u px]
  · rw [lt_div_iff₀ px,lt_div_iff₀ pa]
    linarith only [(step_exp p.2.symm).double b px h]

end Dissertation.Phase2.Compounds.Exponential
