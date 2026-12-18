import SurrealAnalysis.NormalForms.P2CuestaScales
import SurrealAnalysis.Ordinals.Selectors

/-! B218. Uniform genetic admission of the clamped leading monomial. -/
noncomputable section
universe u
namespace Dissertation.Phase2.GeneticLeading
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.CutReview
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.Selectors
open Dissertation.Phase2.Cuesta
open scoped Classical
variable {x y z : Surreal.{u}}

def p (x : Surreal.{u}) := max 1 x
def M (x : Surreal.{u}) := omegaMap (ind (p x))
def J (x : Surreal.{u}) := M |x|
theorem pp (x : Surreal.{u}) : 0 < p x := zero_lt_one.trans_le (le_max_left _ _)
theorem mp (x : Surreal.{u}) : 0 < M x := omega_pos _
theorem arch (x : Surreal.{u}) : Arch (p x) (M x) := ind_spec (pp x).ne'
theorem same (h : x ≤ y) (d : Dom (p y) (p x)) : M x = M y := by
  have le : p x ≤ p y := max_le_max le_rfl h
  exact congrArg omegaMap ((ind_eq_iff (pp x).ne').mpr
    ⟨(posDom (pp x).le le).trans (arch y).1,(arch y).2.trans d⟩)

def L (x v : Surreal.{u}) := if Dom (p x) (p v) then M v / 2 else p v
def R (x w : Surreal.{u}) := if Dom (p w) (p x) then M w + M w else p w
def sides (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨insert 0 (L x '' A.L),R x '' A.R⟩

theorem bounds {A : Sides.{u}} (h : Presents A x) : Between (sides x A) (M x) := by
  constructor
  · rintro _ (rfl|⟨v,hv,rfl⟩)
    · exact mp _
    unfold L
    split
    next d => rw [same (h.1.1 v hv).le d]; exact half_lt_self (mp _)
    next d => exact lt_of_not_ge fun e => d ((arch x).1.trans (posDom (mp x).le e))
  · rintro _ ⟨w,hw,rfl⟩
    unfold R
    split
    next d => rw [← same (h.1.2 w hw).le d]; exact lt_add_of_pos_right _ (mp _)
    next d => exact lt_of_not_ge fun e => d ((posDom (pp w).le e).trans (arch x).2)

theorem priorLift (h : Prior y z) (e : Extends z x) : Prior y x :=
  ⟨⟨h.1.1.trans e.1,fun i a => (h.1.2 i a).trans (e.2 i (a.trans_le h.1.1))⟩,
   fun eq => (prior_shorter h).not_le (eq ▸ e.1 : Dissertation.B060.length z ≤ Dissertation.B060.length y)⟩

theorem uniform {A : Sides.{u}} (h : Presents A x) : Presents (sides x A) (M x) := by
  have b := bounds h
  by_cases small : x ≤ 1
  · have e : M x = 1 := by simp [M,p,max_eq_left small,ind_one,om_zero]
    refine ⟨b,fun y hy => ?_⟩
    rw [e,← above_small (le_refl (0 : Surreal.{u})) zero_lt_one]
    exact (above_presents 0).2 y ⟨fun t r => (show t = (0 : Surreal.{u}) from r).trans_lt
      (hy.1 _ (.inl rfl)),fun _ e => False.elim e⟩
  have px : p x = x := max_eq_right (le_of_not_ge small)
  have ex : Extends (M x) x := by
    have e : Extends (M x) (p x) := omega_first (pp x) (arch x)
    rw [px] at e
    exact e
  have pr := mp x
  have half : Between (canonical (M x)) (M x / 2) := by
    apply canonical_interval.mpr
    apply omega_first (half_pos pr)
    refine ⟨posDom (half_pos pr).le (half_lt_self pr).le,2,?_⟩
    change |M x| ≤ ((2 : ℕ) : Surreal.{u}) * |M x / 2|
    rw [abs_of_pos pr,abs_of_pos (half_pos pr),Nat.cast_ofNat,two_mul,add_halves]
  have twice : Between (canonical (M x)) (M x + M x) :=
    canonical_interval.mpr (omega_first (add_pos pr pr)
      ⟨(Dom.refl _).add (Dom.refl _),posDom pr.le (le_add_of_nonneg_right pr.le)⟩)
  apply output_test.mpr
  refine ⟨b,?_,?_⟩
  · intro y hy
    obtain ⟨v,hv,l⟩ := (inverse_domination h).1 y
      ⟨priorLift hy.1 ex,(canonical_interval.mpr ex).1 y hy⟩
    refine ⟨L x v,.inr ⟨v,hv,rfl⟩,?_⟩
    unfold L
    split
    next d => rw [same (h.1.1 v hv).le d]; exact (half.1 y hy).le
    next => exact l.trans (le_max_right _ _)
  · intro y hy
    obtain ⟨w,hw,l⟩ := (inverse_domination h).2 y
      ⟨priorLift hy.1 ex,(canonical_interval.mpr ex).2 y hy⟩
    refine ⟨R x w,⟨w,hw,rfl⟩,?_⟩
    unfold R
    split
    next d => rw [← same (h.1.2 w hw).le d]; exact (twice.2 y hy).le
    next => exact max_le (((le_of_not_ge small).trans (h.1.2 w hw).le).trans l) l

/-- Slot-free comparison. A successful test inserts zero, otherwise
every left option is -1. -/
def trial (x y : Surreal.{u}) (n : ℕ) := step (n * p y - p x) - 1
def test (x y : Surreal.{u}) : Surreal.{u} := if Dom (p x) (p y) then 1 else 0
def tests (x y : Surreal.{u}) : Sides.{u} := ⟨Set.range (trial x y),∅⟩

theorem tests_uniform (x y : Surreal.{u}) : Presents (tests x y) (test x y) := by
  unfold test Dom
  rw [abs_of_pos (pp x),abs_of_pos (pp y)]
  split
  next h =>
    obtain ⟨n,hn⟩ := h
    have e : trial x y n = 0 := by simp [trial,step,not_lt.mpr (sub_nonneg.mpr hn)]
    have one := above_presents (0 : Surreal.{u})
    rw [above_small le_rfl zero_lt_one] at one
    refine ⟨⟨?_,fun _ h => False.elim h⟩,fun t ht => one.2 t ⟨?_,fun _ h => False.elim h⟩⟩
    · rintro _ ⟨k,rfl⟩
      unfold trial step
      split <;> norm_num
    · rintro _ rfl
      exact ht.1 0 ⟨n,e⟩
  next h =>
    refine ⟨⟨?_,fun _ a => False.elim a⟩,fun t _ => ?_⟩
    · rintro _ ⟨k,rfl⟩
      have l : (k : Surreal.{u}) * p y < p x := lt_of_not_ge fun a => h ⟨k,a⟩
      simp [trial,step,sub_neg.mpr l]
    · rw [Dissertation.B060.length_zero]
      exact Ordinal.zero_le _

def pair (a b : α) (i : Fin 2) := if i = 0 then a else b

theorem near_dom (h : |x-y| < 1) : Dom (p |x|) (p |y|) := by
  have l : |x| ≤ |x-y| + |y| := by simpa using abs_add (x-y) y
  have a : (1 : Surreal.{u}) ≤ p |y| := le_max_left _ _
  have b : |y| ≤ p |y| := le_max_right _ _
  exact (posDom (pp _).le (max_le (a.trans (le_add_of_nonneg_right (pp _).le))
    (l.trans (add_le_add (h.le.trans a) b)))).trans ((Dom.refl _).add (Dom.refl _))

theorem locally_constant (h : |x-y| < 1) : J x = J y := by
  rcases le_total |x| |y| with l|l
  · exact same l (near_dom (by rwa [abs_sub_comm]))
  exact (same l (near_dom h)).symm

theorem fixed {a : Surreal.{u}} (h : 0 ≤ a) : J (omegaMap a) = omegaMap a := by
  have l := om_strict.monotone h
  rw [om_zero] at l
  rw [J,abs_of_pos (omega_pos _),M,p,max_eq_right l,ind_omega]

theorem finite (h : Dom x 1) : J x = 1 := by
  have d : Dom (p |x|) 1 := by
    rcases le_total |x| 1 with l|l
    · rw [p,max_eq_left l]; exact Dom.refl _
    rw [p,max_eq_right l]
    exact (Dom.of_le (abs_abs x).le).trans h
  have e : ind (p |x|) = 0 := (ind_eq_iff (pp _).ne').mpr (by
    rw [om_zero]; exact ⟨d,posDom zero_le_one (le_max_left _ _)⟩)
  rw [J,M,e,om_zero]

end Dissertation.Phase2.GeneticLeading
