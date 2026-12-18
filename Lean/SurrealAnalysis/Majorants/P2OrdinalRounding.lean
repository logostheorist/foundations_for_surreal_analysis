import SurrealAnalysis.Majorants.P2OrdinalHead

/-! The three cases of alphanulldef. Separate the rounding of the
exponent, which may hit the last term of the head, from rounding a scalar. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Majorants
open Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta Dissertation.Phase2.Truncations
open Scale (coeff)
open Ordinal _root_.Order
open scoped Classical NaturalOps
local notation "ι" => Ordinal.toSurreal

theorem coeff_le {x y : Surreal.{u}} (h : ∀ d, coeff x d ≤ coeff y d) : x ≤ y := by
  by_contra! l
  obtain ⟨e,_,_,p⟩ := Scale.first_nonzero (sub_pos.mpr l).ne'
  have a := p.mpr (sub_pos.mpr l)
  rw [coeff_sub] at a
  exact (h e).not_lt (sub_pos.mp a)

theorem ceil_real (r : ℝ) : alpha (real.{u} r) = ⌈r⌉₊ := by
  apply (cell _ _).mpr
  constructor
  · rw [Passing.cast,← map_natCast real]
    exact real_strict.monotone (Nat.le_ceil r)
  · intro b l
    obtain ⟨n,rfl⟩ := lt_omega0.mp (l.trans (nat_lt_omega0 _))
    rw [Passing.cast,← map_natCast real]
    exact real_strict (Nat.lt_ceil.mp (by exact_mod_cast l))

theorem negative_case {x : Surreal.{u}} {e : Scale.{u}} (a : Above e x (H x))
    (z : coeff (H x) e = 0) (neg : coeff x e < 0) : alpha x = head x :=
  le_antisymm (least (compare_coeff a (neg.trans_eq z.symm)).le) (head_le _)

def nextPower (e : Scale.{u}) := (onto (ι (alpha (power e)))).choose

theorem next_spec (e : Scale.{u}) : power (nextPower e) = ι (alpha (power e)) :=
  (onto _).choose_spec

theorem below_next {e d : Scale.{u}} (h : e.val ≤ d.val) (l : d.val < (nextPower e).val)
    (a : Ordinal.{u}) : coeff (ι a) d = 0 := by
  by_contra ne
  obtain ⟨b,t⟩ := (ord_good ne).1
  have k := power_le.mpr h
  rw [t] at k
  have m := power_lt.mpr l
  rw [t,next_spec] at m
  exact m.not_le (toSurreal.monotone (least k))

def rounded (x : Surreal.{u}) (e : Scale.{u}) (n : ℕ) :=
  head x ♯ ((omega0 ^ alpha (power e)) ⨳ (n:Ordinal.{u}))

theorem rounded_value (x : Surreal.{u}) (e : Scale.{u}) (n : ℕ) :
    ι (rounded x e n) = H x + pure (nextPower e) (n:ℝ) := by
  rw [rounded,emb_add,emb_mul,Passing.cast,← Passing.omega_ordinal,← next_spec,scale_value,
    pure_eq,map_natCast,H]

theorem same_above (x : Surreal.{u}) (e : Scale.{u}) (n : ℕ) :
    Above (nextPower e) (H x) (ι (rounded x e n)) := by
  intro d l
  rw [rounded_value,Scale.coeff_add,Pi.add_apply,pure_coeff,if_neg l.ne,add_zero]

theorem at_next (x : Surreal.{u}) (e : Scale.{u}) (n : ℕ) :
    coeff (ι (rounded x e n)) (nextPower e) = coeff (H x) (nextPower e) + n := by
  rw [rounded_value,Scale.coeff_add,Pi.add_apply,pure_coeff,if_pos rfl]

theorem between_coeff {x : Surreal.{u}} {e : Scale.{u}} {n : ℕ} {b : Ordinal.{u}}
    (z : ∀ d : Scale.{u}, d.val ≤ e.val → coeff (H x) d = 0)
    (l : H x ≤ ι b) (r : b < rounded x e n) :
    Above (nextPower e) (ι b) (H x) ∧ coeff (ι b) (nextPower e) <
      coeff (H x) (nextPower e) + n := by
  have t := same_above x e n
  have g := above_interval t l (toSurreal.monotone r.le)
  refine ⟨fun d k => (g d k).trans (t d k).symm,?_⟩
  by_contra! w
  apply (toSurreal.strictMono r).not_le
  apply coeff_le
  intro d
  rcases lt_trichotomy d.val (nextPower e).val with a|a|a
  · rw [rounded_value,Scale.coeff_add,Pi.add_apply,pure_coeff,if_neg a.ne',add_zero]
    rcases le_total d.val e.val with u|u
    · rw [z d u]; exact ord_nonneg b d
    rw [show coeff (H x) d = 0 from below_next u a (head x)]
    exact ord_nonneg b d
  · rw [Scale.ext_val a,at_next]; exact w
  · exact (g d a).symm.le

theorem round_coeff {x : Surreal.{u}} {e : Scale.{u}} (a : Above e x (H x))
    (z : ∀ d : Scale.{u}, d.val ≤ e.val → coeff (H x) d = 0)
    (p : 0 < coeff x e) (ord : IsOrd (power e)) (bad : ¬Good (power e) (coeff x e)) :
    alpha x = head x ♯ ((omega0 ^ alpha (power e)) ⨳ alpha (real (coeff x e))) := by
  have eq : nextPower e = e := by
    obtain ⟨k,g⟩ := ord
    have m : power (nextPower e) = power e := by rw [next_spec,g,fixed]
    exact Scale.ext_val (le_antisymm (power_le.mp m.le) (power_le.mp m.ge))
  let n := ⌈coeff x e⌉₊
  have gt : coeff x e < (n:ℝ) := lt_of_le_of_ne (Nat.le_ceil _)
    (fun t => bad ⟨ord,n,Nat.ceil_pos.mpr p,t⟩)
  rw [ceil_real]
  apply le_antisymm
  · apply least
    change x ≤ ι (rounded x e n)
    have h := same_above x e n
    have t := at_next x e n
    rw [eq] at h t
    rw [z e le_rfl,zero_add] at t
    exact (compare_coeff (fun d l => (a d l).trans (h d l)) (gt.trans_eq t.symm)).le
  · by_contra! l
    have k := major x
    have u : H x < x := compare_coeff (fun d h => (a d h).symm) ((z e le_rfl).trans_lt p)
    obtain ⟨b,m⟩ := between_coeff (n := n) z (u.le.trans k) l
    rw [eq] at b m
    rw [z e le_rfl,zero_add] at m
    have i := monotone_coeff (e := e) (fun d v => (a d v).trans (b d v).symm) k
    obtain ⟨j,v,_⟩ := ord_coeff (alpha x) e
    rw [v] at m i
    exact m.not_le (Nat.cast_le.mpr (Nat.ceil_le.mpr i))

end Dissertation.Phase2.Majorants
