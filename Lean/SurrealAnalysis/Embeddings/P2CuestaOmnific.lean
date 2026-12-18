import SurrealAnalysis.NormalForms.P2CuestaDecomposition
import SurrealAnalysis.Trees.P2SignSequence
import Mathlib.Algebra.Ring.Subring.Basic

/-! §2.2. Omnific integers form a maximal discrete subring and an integer
part of the ordered field. Every surreal is a quotient of two such integers. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff term active)

variable {x y : Surreal.{u}}

theorem pure_omnific (h : PurelyInfinite x) : Omnific x := by
  simpa using integer_sum h 0

theorem omnific_mul (hx : Omnific x) (hy : Omnific y) : Omnific (x*y) := by
  obtain ⟨a,ha,k,rfl⟩ := omnific_decomposition.1 hx
  obtain ⟨b,hb,l,rfl⟩ := omnific_decomposition.1 hy
  have g := omnific_iff.1 (pure_omnific (pure_mul_mem ha hb))
  have h := (omnific_iff.1 (pure_omnific ha)).int l
  have t := (omnific_iff.1 hy).int k
  rw [add_mul,mul_add,mul_comm a (l : Surreal)]
  exact omnific_iff.2 ((g.add h).add t)

def omnificRing : Subring Surreal.{u} where
  carrier := {x | Omnific x}
  zero_mem' := pure_omnific pure_zero_mem
  one_mem' := omnific_iff.2 one_gap
  add_mem' hx hy := omnific_iff.2 ((omnific_iff.1 hx).add (omnific_iff.1 hy))
  neg_mem' hx := omnific_iff.2 (omnific_iff.1 hx).neg
  mul_mem' := omnific_mul

@[simp] theorem omnificRing_mem : x ∈ omnificRing ↔ Omnific x := Iff.rfl

def Discrete (S : Subring Surreal.{u}) := ∀ x ∈ S, 0 < x → 1 ≤ x

theorem omnific_discrete : Discrete omnificRing.{u} := by
  intro x hx hp
  by_contra! h
  have g := (omnific_iff.1 hx).to_prefix (y := 0) (by rwa [zero_sub,abs_neg,abs_of_pos hp])
  exact hp.ne (Signs.extends_antisymm (Signs.zero_prefix x) g)

theorem integer_part (x : Surreal.{u}) : ∃! z, z ∈ omnificRing ∧ z ≤ x ∧ x < z+1 := by
  obtain ⟨k,h⟩ := near_omnific x
  let z := unitScale.weak.trunc x + k
  have hz : z ∈ omnificRing := integer_sum (decomposition x).1 k
  have near : |x-z| < 1 := h
  have unique : ∀ a b : Surreal.{u}, a ∈ omnificRing → b ∈ omnificRing →
      a ≤ x → x < b+1 → a ≤ b := by
    intro a b ha hb hax hxb
    by_contra! lt
    have e := omnific_discrete (a-b) (omnificRing.sub_mem ha hb) (sub_pos.2 lt)
    linarith
  have existsFloor : ∃ a, a ∈ omnificRing ∧ a ≤ x ∧ x < a+1 := by
    rcases le_or_lt z x with le|lt
    · exact ⟨z,hz,le,by linarith [abs_lt.1 near]⟩
    · exact ⟨z-1,omnificRing.sub_mem hz omnificRing.one_mem,by linarith [abs_lt.1 near],
        by rwa [sub_add_cancel]⟩
  obtain ⟨a,m,l,r⟩ := existsFloor
  exact ⟨a,⟨m,l,r⟩,fun b ⟨n,i,j⟩ => le_antisymm (unique _ _ n m i r) (unique _ _ m n l j)⟩

theorem omnific_maximal {S : Subring Surreal.{u}} (hs : Discrete S) (h : omnificRing ≤ S) :
    S = omnificRing := by
  apply le_antisymm _ h
  intro x hx
  obtain ⟨z,⟨m,l,r⟩,_⟩ := integer_part x
  rcases l.eq_or_lt with e|k
  · exact e ▸ m
  · have n := hs _ (S.sub_mem hx (h m)) (sub_pos.2 k)
    linarith

theorem clear_support (x : Surreal.{u}) :
    ∃ a, 0 < a ∧ PurelyInfinite (x * omegaMap a) := by
  have := Scale.small_support x
  let S := insert (0 : Surreal.{u}) ((fun e => -power e) '' active x)
  have : Small.{u} S := by unfold S; infer_instance
  let A : Sides.{u} := ⟨S,∅⟩
  have : Small.{u} A.L := ‹Small.{u} S›
  have : Small.{u} A.R := show Small.{u} (∅ : Set Surreal) by infer_instance
  obtain ⟨a,h,_⟩ := small_value (A := A) (fun _ _ _ hr => False.elim hr)
  refine ⟨a,h.1.1 0 (Set.mem_insert _ _),pure_iff.2 ?_⟩
  intro e he
  obtain ⟨d,hd,b,hb,k⟩ := product_support he
  have ha : -power d < a := h.1.1 _ (Set.mem_insert_of_mem _ ⟨d,hd,rfl⟩)
  obtain ⟨m,rfl⟩ := onto a
  rw [scale_value,← pure_one] at hb
  obtain rfl := pure_active hb
  rw [← k,← scale_value d,← scale_value m,← omega_add,← om_zero]
  exact om_strict (by rw [add_comm]; exact neg_lt_iff_pos_add.1 ha)

theorem fraction_field (x : Surreal.{u}) :
    ∃ a ∈ omnificRing, ∃ b ∈ omnificRing, b ≠ 0 ∧ x = a / b := by
  obtain ⟨z,h,p⟩ := clear_support x
  have nz := (omega_pos z).ne'
  exact ⟨_,pure_omnific p,_,pure_omnific (pure_omega h),nz,(eq_div_iff nz).2 rfl⟩

end Dissertation.Phase2.Cuesta
