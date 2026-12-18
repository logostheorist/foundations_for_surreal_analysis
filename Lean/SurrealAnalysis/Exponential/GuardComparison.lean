import SurrealAnalysis.ExponentTheory.Diagram
import SurrealAnalysis.Majorants.Equality

/-! B073. Transfer Gonshor's guarded cut on arbitrary set representations.
Use the existing surreal quotient throughout. The g-map estimate is derived
from its ordinal cuts. All denominators in the polynomial model are cleared. -/
noncomputable section
universe u
namespace Dissertation.GuardComparison
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_ordinal le_length lt_ordinal_of_length_lt)
open Dissertation.ExpOptions Dissertation.ExpDiagram Dissertation.LeaderGraph
local notation "ι" => Ordinal.toSurreal
local notation "W" => omegaMap

/-- No branch to the right of an ordinal is a proper sign prefix.
This implies that W(a) is at least a, including at limit ordinals. -/
theorem ordinal_le_omega (a : Ordinal.{u}) : ι a ≤ W (ι a) := by
  let e := (onto (ι a)).choose
  have pe : power e = ι a := (onto (ι a)).choose_spec
  have ae : length (ι a) ≤ length e.val := omega_lower _
  have shorter (t : Surreal.{u}) (ht : e.val < t) : length e.val ≤ length t := by
    have pos := e.pos.trans ht
    obtain ⟨f,l,r⟩ := Scale.exists_scale pos.ne'
    have le : e.val ≤ f.val := domScale ((posDom e.pos.le ht.le).trans l)
    refine (scale_simple e f ?_ ?_).trans (f.first t pos l r)
    · intro i _ d b s
      exact (Scale.exponent_compare.mp (Scale.branch_lt b s)).trans_le le
    · intro i hi d b s
      have m := power_lt.mpr (Scale.exponent_compare.mp (Word.minus_lt b s))
      rw [pe] at m
      have len : length (power d) < length (power e) := by
        rw [(power_matches d).1,b.1,(power_matches e).1]
        exact hi
      rw [pe,length_ordinal] at len
      exact (lt_asymm m (lt_ordinal_of_length_lt len)).elim
  change ι a ≤ e.val
  by_contra! h
  obtain ⟨t,u,_,v⟩ := Address.earlier_between h ((shorter _ h).antisymm ae)
  exact (not_le_of_gt v) (shorter t u)

/-- The ordinal instance of Gonshor 10.11. Only positive ordinals are used.
The auxiliary value of g at zero is free. -/
def OrdinalCuts (g : Surreal.{u} → Surreal.{u}) :=
  ∀ a : Ordinal.{u}, 0 < ι a → ∃ c, Leader (ι a) c ∧
    Presents ⟨{c} ∪ {z | ∃ b : Ordinal.{u}, 0 < ι b ∧ b < a ∧ z = g (ι b)},∅⟩ (g (ι a))

theorem g_bound {g : Surreal.{u} → Surreal.{u}} (cuts : OrdinalCuts g)
    (a : Ordinal.{u}) (ha : 0 < ι a) : g (ι a) ≤ ι a + 1 := by
  induction a using Ordinal.induction with
  | h a ih =>
    obtain ⟨c,lc,p⟩ := cuts a ha
    have bound : c ≤ ι a := by
      by_contra! bad
      exact scale_order bad (lc.2.trans (posDom ha.le (ordinal_le_omega a)))
    have hs : ι a < ι (Order.succ a) := toSurreal.strictMono (Order.lt_succ a)
    have hl : length (g (ι a)) ≤ length (ι (Order.succ a)) := by
      refine p.2 _ ⟨?_,fun _ h => False.elim h⟩
      rintro z (r|⟨b,hb,l,rfl⟩)
      · exact (Set.mem_singleton_iff.mp r).trans_lt (bound.trans_lt hs)
      · have k := ih b l hb
        rw [← emb_succ] at k
        exact k.trans_lt ((toSurreal.monotone (Order.succ_le_of_lt l)).trans_lt hs)
    rw [length_ordinal] at hl
    rw [← emb_succ]
    exact (le_length _).trans (toSurreal.monotone hl)

theorem safe_bound {E g : Surreal.{u} → Surreal.{u}}
    (mono : StrictMono E) (idn : Relation E g) (cuts : OrdinalCuts g) (x : Surreal.{u}) :
    ∃ a : Ordinal.{u}, Presents ⟨{0,x},∅⟩ (ι a) ∧ E x < W (W (ι a + 1)) := by
  obtain ⟨a,p,pos,lt⟩ := ceiling x
  exact ⟨a,p,upper_bound mono increasing.monotone lt (ordinal_le_omega a)
    (g_bound cuts a pos) (idn _ pos)⟩

/-- P(t,n) is n! [t]_n. This recurrence uses only ring operations.
The first factor in a quotient is cleared by the same positive factorial. -/
def P (t : Surreal.{u}) : ℕ → Surreal.{u}
  | 0 => 1
  | n+1 => (↑(n+1 : ℕ)) * P t n + t^(n+1)

def F (n : ℕ) : Surreal.{u} := (n.factorial : Surreal.{u})

theorem F_pos (n : ℕ) : 0 < F.{u} n := by
  unfold F
  exact_mod_cast Nat.factorial_pos n

/-- Isolate the field input for the printed Taylor polynomial. The
coefficient c i is specified by c i * i! = 1 in the surreal ring. -/
def series (c : ℕ → Surreal.{u}) (t : Surreal.{u}) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), t^i * c i

theorem clears_series {c : ℕ → Surreal.{u}} (hc : ∀ i, c i * F i = 1)
    (t : Surreal.{u}) (n : ℕ) : series c t n * F n = P t n := by
  induction n with
  | zero => simpa [series,P] using hc 0
  | succ n h =>
    have add : series c t (n+1) = series c t n + t^(n+1) * c (n+1) :=
      Finset.sum_range_succ _ _
    rw [add,add_mul,mul_assoc (t^(n+1)),hc,mul_one,P,← h]
    unfold F
    rw [Nat.factorial_succ,Nat.cast_mul,mul_left_comm]

/-- With the literal polynomial as denominator, the quotient in §6.3
has exactly the graph used in the set of total Right options below. -/
theorem series_right {c : ℕ → Surreal.{u}} (hc : ∀ i, c i * F i = 1)
    (t p H z : Surreal.{u}) (n : ℕ) :
    0 < denom (series c t n) ∧
    (z * denom (series c t n) = num p (series c t n) H ↔
      z * denom (P t n) = num (p * F n) (P t n) H) := by
  refine ⟨denominator_pos _,?_⟩
  rw [← clears_series hc,right_selector,right_selector,← mul_assoc,
    mul_left_inj' (F_pos _).ne']
  simp only [← not_lt,mul_pos_iff_of_pos_right (F_pos _)]

theorem series_left {c : ℕ → Surreal.{u}} (hc : ∀ i, c i * F i = 1)
    (t p z : Surreal.{u}) (n : ℕ) :
    z = p * step (series c t n) * series c t n ↔
    z * F n = p * step (P t n) * P t n := by
  rw [← clears_series hc]
  simp only [step,mul_pos_iff_of_pos_right (F_pos _),← mul_assoc,mul_left_inj' (F_pos _).ne']

theorem even_or_odd {t : Surreal.{u}} (ht : 0 ≤ t) (n : ℕ) :
    F n ≤ P t n := by
  induction n with
  | zero => simp [P,F]
  | succ n h =>
    rw [P]
    unfold F at *
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      (pow_nonneg ht _)

theorem safe_first (t : Surreal.{u}) (n : ℕ) :
    0 < P (max t 0) n ∧ (0 < t → P (max t 0) n = P t n) :=
  ⟨(F_pos n).trans_le (even_or_odd (le_max_right _ _) n),
    fun h => by rw [max_eq_left h.le]⟩

theorem zero_index {t : Surreal.{u}} (ht : 0 < t) :
    P t 0 < P t 1 ∧ (0 < P (-t) 1 → F 3 * P (-t) 1 < P (-t) 3) := by
  constructor
  · simpa [P] using ht
  intro p
  have r : t < 1 := by norm_num [P] at p; linarith
  have s := mul_pos (pow_pos ht 2) (show 0 < 3-t by linarith)
  norm_num [P,F,Nat.factorial]
  linarith only [s]

/-- Common bounds, with E(Left) and E(Right) indexed independently. -/
def common (E : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | z = 0 ∨ ∃ v ∈ A.L, ∃ n, z * F n = E v * P (x-v) n},
   {z | ∃ w ∈ A.R, ∃ n, z * P (w-x) n = E w * F n}⟩

/-- For a lower product the degree is retained so that the positive
factorial is present even when the selector returns zero. -/
def lowerFamily (E : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (A : Sides.{u})
    (useStep : Bool) : Sides.{u} :=
  ⟨(common E x A).L ∪ {z | ∃ w ∈ A.R, ∃ n : ℕ,
    let j := 2*n+1
    let b := P (x-w) j
    if useStep then z * F j = E w * step b * b
    else 0 < b ∧ z * F j = E w * b}, (common E x A).R⟩

def upperOdd (E : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Set (Surreal.{u} × Surreal.{u}) :=
  {(p,d) | ∃ v ∈ A.L, ∃ n : ℕ, p = E v * F (2*n+1) ∧ d = P (v-x) (2*n+1)}

theorem lower_same (E : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (A : Sides.{u}) :
    lowerFamily E x A true = lowerFamily E x A false := by
  unfold lowerFamily
  congr 1
  ext z
  simp only [Set.mem_union,Set.mem_setOf_eq,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro (h|⟨w,m,n,h⟩)
    · exact .inl h
    rw [left_selector] at h
    split at h
    · exact .inr ⟨w,m,n,by assumption,h⟩
    · have hz := (mul_eq_zero.mp h).resolve_right (F_pos _).ne'
      exact .inl (.inl hz)
  · rintro (h|⟨w,m,n,h,g⟩)
    · exact .inl h
    exact .inr ⟨w,m,n,by rw [left_selector,if_pos h,g]⟩

/-- Check the exact quotient of Correction 117 after multiplying numerator
and denominator by a positive factorial f. Its graph agrees with the
selector applied directly to the cleared pair (p*f,d). -/
theorem cleared_quotient (p d H z f : Surreal.{u}) (hf : 0 < f) :
    0 < step d * d + (1-step d)*f ∧
    (z * (step d * d + (1-step d)*f) = num p d H * f ↔
      z * denom d = num (p*f) d H) := by
  rcases lt_or_ge 0 d with h|h
  · simp [step,denom,num,h]
  · simp [step,denom,num,not_lt_of_ge h,hf,mul_left_inj' hf.ne']

/-- The source hypothesis ranges over all set representations.
The conclusion uses the actual monomial majorant, with the same a
for every representation of a fixed input. -/
theorem uniform_transfer {E g : Surreal.{u} → Surreal.{u}}
    (mono : StrictMono E) (idn : Relation E g) (cuts : OrdinalCuts g)
    (source : ∀ x A, Presents A x →
      Presents (guarded (lowerFamily E x A false) (upperOdd E x A)) (E x)) (x : Surreal.{u}) :
    ∃ a : Ordinal.{u}, Presents ⟨{0,x},∅⟩ (ι a) ∧ E x < W (W (ι a + 1)) ∧
      ∀ A, Presents A x →
        Presents (total (lowerFamily E x A true) (upperOdd E x A) (W (W (ι a + 1)))) (E x) := by
  obtain ⟨a,ha,b⟩ := safe_bound mono idn cuts x
  refine ⟨a,ha,b,fun A h => ?_⟩
  rw [lower_same]
  exact same_simplest (source x A h) b

/-- Explicit set presentations. The Left option 0 really is available
in both tests, even though 2 can also be presented with just Left 1. -/
theorem presentations :
    Presents (⟨{0},∅⟩ : Sides.{u}) 1 ∧ Presents (⟨{0,1},∅⟩ : Sides.{u}) 2 := by
  have two : ι (Order.succ (1 : Ordinal.{u})) = 2 := by
    rw [emb_succ,emb_unit,one_add_one_eq_two]
  constructor
  · refine ⟨⟨fun _ h => (Set.mem_singleton_iff.mp h).trans_lt zero_lt_one,
              fun _ h => False.elim h⟩,fun t ht => ?_⟩
    rw [← emb_unit,length_ordinal,← Ordinal.succ_zero]
    apply Order.succ_le_of_lt
    apply toSurreal.lt_iff_lt.mp
    rw [Dissertation.B049.emb_zero]
    exact (ht.1 0 rfl).trans_le (le_length t)
  · refine ⟨⟨?_,fun _ h => False.elim h⟩,fun t ht => ?_⟩
    · intro l hl
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
      rcases hl with rfl|rfl <;> norm_num
    · rw [← two,length_ordinal]
      apply Order.succ_le_of_lt
      apply toSurreal.lt_iff_lt.mp
      rw [emb_unit]
      exact (ht.1 1 (by simp)).trans_le (le_length t)

/-- Omitting n=0 does not fix the problem. At x=2, v=0 the odd
degree 3 already gives -1/3, so the unguarded Right value is -3. -/
theorem degree_three_failure :
    P (-2 : Surreal.{u}) 3 = -2 ∧
    (-3 : Surreal.{u}) * P (-2) 3 = F 3 ∧
    step (P (-2 : Surreal.{u}) 3) = 0 ∧ step (-P (-2 : Surreal.{u}) 3) = 1 := by
  norm_num [P,F,Nat.factorial,step]

end Dissertation.GuardComparison
