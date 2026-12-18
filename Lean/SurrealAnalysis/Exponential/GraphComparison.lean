import SurrealAnalysis.Exponential.GuardComparison

/-! B083. The two errors are independent. Work on the actual surreal
quotient, with the quantifier domain explicit. Absolute value is shorthand
for the two signs in an ordered ring with positive monomials. -/
noncomputable section
universe u
namespace Dissertation.GraphComparison
open Ordinal Dissertation.B047 Dissertation.SurdReview
open Dissertation.ExpDiagram Dissertation.LeaderGraph
open Dissertation.B060 (length length_neg length_add_le nadd_lt_omega_fixed)
local notation "W" => omegaMap
variable {x y : Surreal.{u}} {T : Ordinal.{u}}

theorem positive (t : Surreal.{u}) : 0 < W t := (onto t).choose.pos

theorem shift (u v : Surreal.{u}) : W (u-v) = W u * W (-v) := by
  rw [sub_eq_add_neg]
  generalize -v = b
  obtain ⟨e,rfl⟩ := onto u
  obtain ⟨f,rfl⟩ := onto b
  rw [← power_add,scale_value,scale_value,scale_value]
  rfl

theorem signs (x a b : Surreal.{u}) (p : 0 < a) :
    |x| * a < b ↔ x*a < b ∧ -x*a < b := by
  have eq : |x| * a = |x*a| := by rw [abs_mul,abs_of_pos p]
  rw [eq,abs_lt,neg_mul,neg_lt]
  exact and_comm

/-- The formula as it can be written in the ordered language, with
the domain of its sole universal quantifier specified separately. -/
def Formula (K : Surreal.{u} → Prop) (x y : Surreal.{u}) :=
  x ≠ 0 ∧ ∀ t, K t →
    (t < y → W t < x ∨ W t < -x) ∧ (y < t → x < W t ∧ -x < W t)

theorem formula_iff (K : Surreal.{u} → Prop) : Formula K x y ↔ Graph K x y := by
  simp only [Formula,Graph,abs_eq_max_neg,lt_max_iff,max_lt_iff]

theorem unique_exponent (hx : x ≠ 0) :
    ∃! y, Formula (fun _ => True) x y := by
  obtain ⟨a,h⟩ := leader_exists hx
  refine ⟨a,(formula_iff _).mpr (valid _ h),fun y p => ?_⟩
  have dense : Dense (fun _ : Surreal.{u} => True) := by
    intro u v _ _ l
    obtain ⟨t,h₁,h₂⟩ := Dissertation.B045.interpolate (fun _ : PUnit.{u+1} => u)
      (fun _ : PUnit.{u+1} => v) (fun _ _ => l)
    exact ⟨t,trivial,h₁ .unit,h₂ .unit⟩
  exact Dissertation.LeaderGraph.unique dense trivial trivial ((formula_iff _).mp p) (valid _ h)

/-- Keeping the second clause of the draft defeats ind(1)=0 even
when z has been correctly restricted to the positive ray. -/
def Last (x y : Surreal.{u}) :=
  ∀ w, y < w → ∃ v, v < 0 ∧ |x| * W w < W v

theorem wrong_direction : Graph (fun _ => True) (1 : Surreal.{u}) 0 ∧
    ¬ Last (1 : Surreal.{u}) 0 := by
  constructor
  · apply valid
    rw [Leader,unit]
    exact ⟨Dissertation.B045.Dom.refl _,Dissertation.B045.Dom.refl _⟩
  · intro h
    obtain ⟨v,hv,b⟩ := h 1 zero_lt_one
    rw [abs_one,one_mul] at b
    exact lt_asymm b (increasing (hv.trans zero_lt_one))

/-- A further tempting edit changes W(w) to W(-w) in the last clause.
This still imposes only upper bounds. The incorrect output 1 passes. -/
theorem sign_change_insufficient :
    ((∀ t : Surreal.{u}, 0 < t → |(1 : Surreal.{u})| * W (-1) < W t) ∧
      (∀ w : Surreal.{u}, 1 < w → ∃ v : Surreal.{u}, v < 0 ∧ |(1 : Surreal.{u})| * W (-w) < W v)) ∧
    ¬ Graph (fun _ => True) (1 : Surreal.{u}) 1 := by
  simp only [abs_one,one_mul]
  refine ⟨⟨fun t ht => increasing ((neg_lt_zero.mpr zero_lt_one).trans ht),
    fun w hw => ⟨-1,neg_lt_zero.mpr zero_lt_one,increasing (neg_lt_neg hw)⟩⟩,?_⟩
  intro h
  have u := (h.2 0 trivial).1 zero_lt_one
  rw [unit,abs_one] at u
  exact lt_irrefl _ u

/-- One candidate exponent, shared by all positive tolerances. -/
def Normalized (K : Surreal.{u} → Prop) (x y : Surreal.{u}) :=
  x ≠ 0 ∧ ∀ r, K r → 0 < r →
    W (-r) < |x| * W (-y) ∧ |x| * W (-y) < W r

theorem normalized_iff {K : Surreal.{u} → Prop}
    (sub : ∀ a b, K a → K b → K (a-b)) (add : ∀ a b, K a → K b → K (a+b))
    (hy : K y) : Normalized K x y ↔ Graph K x y := by
  constructor
  · intro h
    refine ⟨h.1,fun t ht => ⟨?_,?_⟩⟩
    · intro l
      have z := (h.2 (y-t) (sub _ _ hy ht) (sub_pos.mpr l)).1
      rw [neg_sub,shift] at z
      exact (mul_lt_mul_iff_of_pos_right (positive _)).mp z
    · intro l
      have z := (h.2 (t-y) (sub _ _ ht hy) (sub_pos.mpr l)).2
      rw [shift] at z
      exact (mul_lt_mul_iff_of_pos_right (positive _)).mp z
  · intro h
    refine ⟨h.1,fun r hr p => ⟨?_,?_⟩⟩
    · have u := (h.2 (y-r) (sub _ _ hy hr)).1 (sub_lt_self _ p)
      have z := mul_lt_mul_of_pos_right u (positive (-y))
      rw [← shift,show y-r-y = -r by abel] at z
      exact z
    · have u := (h.2 (y+r) (add _ _ hy hr)).2 (lt_add_of_pos_right _ p)
      have z := mul_lt_mul_of_pos_right u (positive (-y))
      rw [← shift,add_sub_cancel_left] at z
      exact z

theorem epsilon_limit (ht : omega0 ^ T = T) : IsLimit T := by
  have hp : 0 < T := by rw [← ht]; exact opow_pos _ omega0_pos
  rw [← ht]
  exact isLimit_opow_left isLimit_omega0 hp.ne'

theorem omega_closed (ht : omega0 ^ T = T) (hx : length x < T) : length (W x) < T :=
  (omega_upper x).trans_lt (((isNormal_opow one_lt_omega0).strictMono hx).trans_eq ht)

theorem epsilon_witness (ht : omega0 ^ T = T) (hx : length x < T) (nz : x ≠ 0) :
    ∃! y, length y < T ∧ Formula (fun t => length t < T) x y := by
  simp only [formula_iff]
  exact tree_witness (epsilon_limit ht) hx nz

theorem normalized_tree (ht : omega0 ^ T = T) (hx : length x < T) (hy : length y < T) :
    Normalized (fun t => length t < T) x y ↔ Leader x y := by
  refine Iff.trans (normalized_iff (fun _ _ a b => sub_closed ht a b) ?_ hy)
    (tree_graph (epsilon_limit ht) hx hy)
  exact fun _ _ a b => (length_add_le _ _).trans_lt (nadd_lt_omega_fixed ht a b)

/-- For positive x this supplies z=-y for item (12), with no dependence
on the tolerance. It also bounds the birthdays of both y and z. -/
theorem common_shift (ht : omega0 ^ T = T) (hx : length x < T) (px : 0 < x) :
    ∃ y, length y ≤ length x ∧ length (-y) ≤ length x ∧
      Graph (fun t => length t < T) x y ∧
      ∀ r, length r < T → 0 < r → W (-r) < x * W (-y) ∧ x * W (-y) < W r := by
  obtain ⟨y,h⟩ := leader_exists px.ne'
  have b := (leader_bound h).1.trans (leader_bound h).2
  have w := ((normalized_tree ht hx (b.trans_lt hx)).mpr h).2
  rw [abs_of_pos px] at w
  exact ⟨y,b,by rwa [length_neg],valid _ h,w⟩

theorem coherent {U : Ordinal.{u}} (hT : IsLimit T) (hU : IsLimit U) (tu : T ≤ U)
    (hx : length x < T) (hy : length y < T) :
    Graph (fun t => length t < T) x y ↔ Graph (fun t => length t < U) x y := by
  rw [tree_graph hT hx hy,tree_graph hU (hx.trans_le tu) (hy.trans_le tu)]

end Dissertation.GraphComparison
