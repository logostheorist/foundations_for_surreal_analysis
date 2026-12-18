import SurrealAnalysis.NormalForms.P2NormalForm
import SurrealAnalysis.Cuts.BirthdayCuts

/-! Comparing surreals by the first differing coefficient.
A bounded dyadic test on a fixed scale forces the entire preceding part. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Scale (active coeff)
variable {x y : Surreal.{u}} {e d : Scale.{u}}

theorem coeff_sub (x y : Surreal.{u}) (d : Scale.{u}) :
    coeff (x-y) d = coeff x d - coeff y d := map_sub d.coordinate _ _

theorem coeff_zero (d : Scale.{u}) : coeff 0 d = 0 := map_zero d.coordinate

def Above (e : Scale.{u}) (x y : Surreal.{u}) :=
  ∀ d : Scale.{u}, e.val < d.val → coeff x d = coeff y d

theorem above_iff : Above e x y ↔ e.weak.trunc x = e.weak.trunc y := by
  constructor
  · intro h
    apply Scale.coeff_injective
    funext d
    rw [Scale.weak_coeff,Scale.weak_coeff]
    split
    next l => exact h d l
    · rfl
  · intro h d l
    have t := congrArg (fun z => coeff z d) h
    simpa only [Scale.weak_coeff,if_pos l] using t

theorem above_mem : Above e x y ↔ e.weak.mem (x-y) := by
  rw [above_iff]
  refine ⟨fun h => ?_, e.weak.trunc_eq⟩
  have p := e.weak.symm (e.weak.close x)
  rw [h] at p
  exact e.weak.trans p (e.weak.close y)

theorem above_interval {z : Surreal.{u}} (h : Above e x y) (l : x ≤ z) (r : z ≤ y) :
    Above e z y := above_mem.mpr (e.weak.interval (above_mem.mp h) l r)

theorem compare_coeff (h : Above e x y) (l : coeff x e < coeff y e) : x < y := by
  have p : 0 < coeff (y-x) e := by rw [coeff_sub]; exact sub_pos.mpr l
  have ne : y-x ≠ 0 := by
    intro eq
    rw [eq,coeff_zero] at p
    exact lt_irrefl _ p
  obtain ⟨d,hd,a,b⟩ := Scale.first_nonzero ne
  rcases lt_trichotomy d.val e.val with v|v|v
  · exact (p.ne' (a e v)).elim
  · rw [Scale.ext_val v] at b
    exact sub_pos.mp (b.mp p)
  · exact (hd (by rw [coeff_sub,h d v,sub_self])).elim

theorem monotone_coeff (h : Above e x y) (l : x ≤ y) : coeff x e ≤ coeff y e :=
  le_of_not_gt fun a => not_lt_of_ge l (compare_coeff (fun d v => (h d v).symm) a)

theorem greatest_scale (hx : x ≠ 0) :
    ∃ e : Scale.{u}, IsGreatest (support x) e.val ∧
      (0 < coeff x e ↔ 0 < x) ∧ Scale.term x e ∈ terms x := by
  obtain ⟨e,h,m,t⟩ := Scale.first_nonzero hx
  refine ⟨e,⟨(mem_support e).mpr h,?_⟩,t,⟨⟨e,(Scale.nonzero_iff _).mp h⟩,rfl⟩⟩
  rintro _ ⟨d,rfl⟩
  exact le_of_not_gt (fun l => (Scale.nonzero_iff _).mpr d.property (m _ l))

theorem truncation_unique (x : Surreal.{u}) (e : Scale.{u}) :
    ∃! y, ∀ d : Scale.{u}, coeff y d = if e.val < d.val then coeff x d else 0 := by
  refine ⟨e.weak.trunc x,Scale.weak_coeff x e,fun y h => Scale.coeff_injective ?_⟩
  exact funext (fun d => (h d).trans (Scale.weak_coeff x e d).symm)

def Truncation (y x : Surreal.{u}) := ∃ e : Scale.{u}, e.weak.trunc x = y

theorem truncation_prefix (t : Truncation y x) : (Address.word y).Prefix (Address.word x) := by
  obtain ⟨e,rfl⟩ := t
  exact e.weak.trunc_prefix x

structure Dyad where
  n : ℕ
  k : ℤ

def Dyad.value (q : Dyad) := (q.k : ℝ) / 2^q.n
def Dyad.scaled (q : Dyad) (e : Scale.{u}) := (q.k : Surreal.{u}) * e.part q.n

theorem dense_dyads {a b : ℝ} (l : a < b) : ∃ q : Dyad, a < q.value ∧ q.value < b := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1 / (b-a)) (one_lt_two : (1:ℝ) < 2)
  have p : 0 < (2:ℝ)^n := pow_pos zero_lt_two _
  have v := (div_lt_iff₀ (sub_pos.mpr l)).mp h
  let r := a*2^n
  refine ⟨⟨n,⌊r⌋ + 1⟩,?_⟩
  change a < ((↑(⌊r⌋ + 1 : ℤ) : ℝ) / 2^n) ∧ _ / (2:ℝ)^n < b
  rw [Int.cast_add,Int.cast_one,lt_div_iff₀ p,div_lt_iff₀ p]
  refine ⟨Int.lt_floor_add_one _,?_⟩
  have hr := Int.floor_le r
  unfold r at *
  linarith

theorem scaled_coeff (q : Dyad) (e : Scale.{u}) : coeff (q.scaled e) e = q.value :=
  (eq_div_iff (pow_pos zero_lt_two q.n).ne').mpr (e.grid_coord q.n q.k)

theorem scaled_above (q : Dyad) (e : Scale.{u}) (x : Surreal.{u}) :
    Above e (x + q.scaled e) x := by
  rw [above_mem,add_sub_cancel_left]
  exact e.grid_weak q.n q.k

theorem scaled_at (q : Dyad) (e : Scale.{u}) (x : Surreal.{u}) (h : coeff x e = 0) :
    coeff (x + q.scaled e) e = q.value := by
  rw [Scale.coeff_add,Pi.add_apply,h,zero_add,scaled_coeff]

/-- The inequalities with *all* dyadic approximations pin the e coefficient
and every higher coefficient. No choice of real embedding is required. -/
theorem bracket_test {r : ℝ} (h : coeff x e = 0) :
    ((∀ q : Dyad, q.value < r → x + q.scaled e < y) ∧
      (∀ q : Dyad, r < q.value → y < x + q.scaled e)) ↔
    Above e y x ∧ coeff y e = r := by
  constructor
  · rintro ⟨l,b⟩
    obtain ⟨q,_,hq⟩ := dense_dyads (sub_one_lt r)
    obtain ⟨t,ht,_⟩ := dense_dyads (lt_add_one r)
    have a : Above e y x := by
      have j := above_interval (e := e)
        (x := x + q.scaled e) (y := x + t.scaled e)
        (fun d v => (scaled_above q _ _ d v).trans (scaled_above t _ _ d v).symm)
        (l q hq).le (b t ht).le
      exact fun d v => (j d v).trans (scaled_above t _ _ d v)
    refine ⟨a,le_antisymm ?_ ?_⟩
    · by_contra! v
      obtain ⟨s,c,f⟩ := dense_dyads v
      have w := monotone_coeff (e := e)
        (fun d k => (a d k).trans (scaled_above s _ _ d k).symm) (b s c).le
      rw [scaled_at _ _ _ h] at w
      exact f.not_le w
    · by_contra! v
      obtain ⟨s,c,f⟩ := dense_dyads v
      have w := monotone_coeff (e := e)
        (fun d k => (scaled_above s _ _ d k).trans (a d k).symm) (l s f).le
      rw [scaled_at _ _ _ h] at w
      exact c.not_le w
  · rintro ⟨a,w⟩
    constructor
    · intro q v
      apply compare_coeff (e := e) (fun d k => (scaled_above q _ _ d k).trans (a d k).symm)
      rwa [w,scaled_at _ _ _ h]
    · intro q v
      apply compare_coeff (e := e) (fun d k => (a d k).trans (scaled_above q _ _ d k).symm)
      rwa [w,scaled_at _ _ _ h]

end Dissertation.Phase2.NormalForm
