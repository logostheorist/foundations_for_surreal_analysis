import SurrealAnalysis.Paths.P2BMPathBounds
import SurrealAnalysis.Trees.P2SignSequence

/-! A cut whose options have short exponents can introduce just one
extra sign in a new exponent. This is a simplicity argument. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue
open Ordinal Signs.Facts
open scoped NaturalOps
variable {x y : Surreal.{u}} {i : Ordinal.{u}}

open Dissertation.B025 Dissertation.B045.Address Scale
variable {a : Ordinal.{u}} {e f : Scale.{u}}

theorem high_agree (l : a < length (power f)) (p : Extends (power f) (power e))
    {d : Scale.{u}} (s : length (power d) ≤ a) : e.val < d.val ↔ f.val < d.val := by
  rw [← power_lt,← power_lt]
  have b := birthday_cone.mpr p
  rcases lt_trichotomy (power f) (power d) with t|t|t
  · exact iff_of_true (b.2 _ ⟨s.trans_lt l,t⟩) t
  · rw [t] at l; exact (l.not_le s).elim
  exact iff_of_false (b.1 _ ⟨s.trans_lt l,t⟩).asymm t.asymm

theorem short_zero (h : Exponents y a) (l : a < length (power f)) :
    coeff y f = 0 := not_ne_iff.mp fun t => l.not_le (h f (f.nonzero_iff.mp t))

theorem swap_point (m : e ∈ active x) (r : a < length (power f))
    (p : Extends (power f) (power e)) (q : ∀ d, Scale.earlier x e d → length (power d) ≤ a)
    (h : Exponents y a) :
    (y < x → y < point x e f) ∧ (x < y → point x e f < y) := by
  let z := point x e f
  have ca (d : Scale.{u}) (t : f.val < d.val) :
      coeff z d = if e.val < d.val then coeff x d else 0 := by
    simp only [z,Scale.point,Scale.head,coeff_add,Pi.add_apply,weak_coeff,orient]
    split_ifs <;> simp [neg_coeff,coeff_of_scale,t.ne]
  have cb : coeff z f = if 0 < term x e then 1 else -1 := by
    have v : (if e.val < f.val then coeff x f else 0) = 0 := by
      split
      next t => exact not_ne_iff.mp fun u => r.not_le (q f ⟨f.nonzero_iff.mp u,t⟩)
      · rfl
    simp only [z,Scale.point,Scale.head,coeff_add,Pi.add_apply,weak_coeff,v,zero_add,orient]
    split <;> simp [neg_coeff,coeff_of_scale]
  have cross (t : y ≤ x ∧ z ≤ y ∨ x ≤ y ∧ y ≤ z) : False := by
    have top (d : Scale.{u}) (u : e.val ≤ d.val) (v : f.val ≤ d.val) : Above d y x := by
      have g : Above d z x := fun b l => (ca b (v.trans_lt l)).trans (if_pos (u.trans_lt l))
      rcases t with k|k
      · exact above_interval g k.2 k.1
      have j := above_interval (fun b l => (g b l).symm : Above d x z) k.1 k.2
      exact fun b l => (j b l).trans (g b l)
    have both (d : Scale.{u}) (u : e.val < d.val) (v : f.val < d.val) : coeff y d = coeff x d := by
      rcases le_total e.val f.val with l|l
      · exact top f l le_rfl d v
      exact top e le_rfl l d u
    have hx : Above e y x := by
      intro d l
      by_cases s : length (power d) ≤ a
      · exact both d l ((high_agree r p s).mp l)
      rw [short_zero h (lt_of_not_ge s)]
      exact (not_ne_iff.mp fun k => s (q d ⟨d.nonzero_iff.mp k,l⟩)).symm
    have hz : Above f y z := by
      intro d l
      rw [ca d l]
      split
      next u => exact hx d u
      next u => exact short_zero h (lt_of_not_ge fun s => u ((high_agree r p s).mpr l))
    have ye := short_zero h (r.trans_le (show length (power f) ≤ length (power e) from p.1))
    have yf := short_zero h r
    rcases t with k|k
    · have le := monotone_coeff hx k.1
      rw [ye] at le
      have good : 0 < term x e := by rw [term_eq]; exact scaled_pos _ (le.lt_of_ne (e.nonzero_iff.mpr m).symm)
      have bad := monotone_coeff (fun d l => (hz d l).symm : Above f z y) k.2
      rw [cb,yf,if_pos good] at bad
      exact zero_lt_one.not_le bad
    have le := monotone_coeff (fun d l => (hx d l).symm : Above e x y) k.1
    rw [ye] at le
    have bad := monotone_coeff hz k.2
    have neg : ¬ 0 < term x e := by
      rw [term_eq]
      exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos e.pos.le (by simpa using real_strict.monotone le))
    rw [cb,yf,if_neg neg] at bad
    exact (neg_lt_zero.mpr zero_lt_one).not_le bad
  exact ⟨fun l => lt_of_not_ge fun u => cross (.inl ⟨l.le,u⟩),
    fun l => lt_of_not_ge fun u => cross (.inr ⟨l.le,u⟩)⟩


theorem cut_exponents {A : Sides.{u}} (u : Presents A x)
    (left : ∀ y ∈ A.L, Exponents y a) (right : ∀ y ∈ A.R, Exponents y a) :
    Exponents x (a+1) := by
  intro d hd
  by_contra! bad
  let s := {b : active x | a < length (power b.val)}
  have ne : s.Nonempty := ⟨⟨d,hd⟩,(Order.lt_succ a).trans bad⟩
  let b := (wf_support x).min s ne
  let e := b.val
  have m : e ∈ active x := b.property
  have l : a < length (power e) := (wf_support x).min_mem s ne
  have q : ∀ t, Scale.earlier x e t → length (power t) ≤ a := by
    intro t ht
    exact le_of_not_gt fun j => (wf_support x).not_lt_min s ne
      (show (⟨t,ht.1⟩ : active x) ∈ s from j) ht.2
  obtain ⟨f,v⟩ := Dissertation.B047.onto (Signs.restrict (power e) (a+1) (Order.succ_le_of_lt l))
  have r : length (power f) = a+1 := by rw [v,Signs.length_restrict]
  have k := (Order.lt_succ a).trans_eq r.symm
  have p : Extends (power f) (power e) := by rw [v]; exact Signs.restrict_prefix _ _
  have sep : Between A (Scale.point x e f) :=
    ⟨fun y t => (swap_point m k p q (left y t)).1 (u.1.1 _ t),
     fun y t => (swap_point m k p q (right y t)).2 (u.1.2 _ t)⟩
  have simple : f.weak.Simple (Scale.head x e) :=
    Scale.gap_iff.mp (fun g hg => (high_agree k p (q g hg)).mp hg.2)
  have pre : Extends f.val e.val := by
    rw [← scale_value f,← scale_value e]; exact Cuesta.omega_prefix p
  have pp : Extends (Scale.point x e f) x := by
    apply chain_prefix _ (normalized_prefix m)
    have t : e.weak.Simple (Scale.head x e) := e.weak.simple x
    unfold Scale.point orient
    split
    · exact (translated _ t simple (Dom.refl _)).mpr pre
    simpa only [neg_add_rev,neg_neg,add_comm] using reverse_prefix
      ((translated _ (e.weak.simple_neg t) (f.weak.simple_neg simple) (Dom.refl _)).mpr pre)
  have eq : Scale.point x e f = x :=
    Classical.byContradiction fun z => (prior_shorter ⟨pp,z⟩).not_le (u.2 _ sep)
  have nd : f.val ≠ d.val := fun j => bad.ne (r.symm.trans (congrArg (fun t => length (power t)) (ext_val j)))
  have z : coeff (Scale.head x e) d = 0 := by
    rw [Scale.head,weak_coeff,if_neg]
    exact fun j => bad.not_le ((q d ⟨hd,j⟩).trans (Order.le_succ _))
  apply d.nonzero_iff.mpr hd
  rw [← eq,Scale.point,coeff_add,Pi.add_apply,z,zero_add,orient]
  split <;> simp [neg_coeff,coeff_of_scale,nd]

theorem h_step : HStep.{u} := by
  have step (a : Ordinal.{u}) : ∀ y, length y = a → Exponents (Signs.Growth.h y) (a+1) := by
    induction a using Ordinal.induction with
    | h a ih =>
      intro y eq
      have earlier (t : Surreal.{u}) (p : Prior t y) : Exponents (Signs.Growth.h t) a := by
        have v := (prior_shorter p).trans_eq eq
        exact fun _ m => (ih _ v t rfl _ m).trans (Order.succ_le_of_lt v)
      apply cut_exponents (Signs.Growth.h_canonical y)
      · rintro _ (rfl|⟨t,ht,rfl⟩)
        · intro e m; exact (e.nonzero_iff.mpr m (coeff_zero _)).elim
        exact earlier t ht.1
      · rintro _ (⟨t,ht,rfl⟩|⟨n,rfl⟩)
        · exact earlier t ht.1
        intro e m
        obtain ⟨d,rfl⟩ := Dissertation.B047.onto y
        rw [scale_value] at m
        change e ∈ active (d.part n) at m
        rw [grid_part,← pure_eq] at m
        rw [← pure_active m,eq]
  exact fun y => step _ y rfl

end Dissertation.Phase2.Paths
