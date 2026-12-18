import SurrealAnalysis.Exponential.P2ExpImage

/-! The exponential image contains every positive surreal. The auxiliary
field only witnesses existence. Its elements are not genetic option terms. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B025 Dissertation.SurdReview Cuesta Cuesta.Ehrlich Signs
open Dissertation.B060 (length)
open Filter
open scoped Dissertation.Phase2.Cuesta

variable {F : Subfield Surreal.{u}} {x t : Surreal.{u}}

theorem improve_left (p : 0 < x) (h : candidate t < x) :
    t < t + (1-candidate t/x) ∧ candidate (t + (1-candidate t/x)) < x := by
  have u := sub_pos.mpr ((div_lt_one p).mpr h)
  have v := lt_add_of_pos_right t u
  have k := tangent v.ne'
  rw [show 1+(t-(t+(1-candidate t/x))) = candidate t/x by ring,
    ← mul_div_assoc,div_lt_iff₀ p,mul_comm (candidate t) x] at k
  exact ⟨v,lt_of_mul_lt_mul_right k (exponential.1 t).le⟩

theorem improve_right (h : x < candidate t) :
    t + (x/candidate t-1) < t ∧ x < candidate (t + (x/candidate t-1)) := by
  have u := sub_neg.mpr ((div_lt_one (exponential.1 t)).mpr h)
  have v := add_lt_of_neg_right t u
  have k := tangent v.ne'
  rw [show 1+(t+(x/candidate t-1)-t) = x/candidate t by ring,
    mul_div_cancel₀ _ (exponential.1 t).ne'] at k
  exact ⟨v,k⟩

theorem preimage_prefix [Small.{u} F] (i : Initial F) (r : Witness.Hull.RootClosed F)
    (ef : ∀ t ∈ F, candidate t ∈ F) (px : 0 < x) (fx : x ∈ F) :
    ∃ z, candidate z = x ∨ z ∉ F ∧ Extends (candidate z) x := by
  by_cases h : ∃ z : F, candidate z = x
  · obtain ⟨z,e⟩ := h
    exact ⟨z,.inl e⟩
  have ne (z : F) : candidate z ≠ x := fun e => h ⟨z,e⟩
  let L := {z : F | candidate z < x}
  let R := {z : F | x < candidate z}
  have inc := exponential.{u}.2.1
  have small : candidate (-x⁻¹) < x := by
    by_cases k : x < 1
    · have e := tangent (x := -x⁻¹) (y := 0) (neg_ne_zero.mpr (inv_pos.mpr px).ne')
      rw [at_zero,zero_sub,neg_neg] at e
      have g := (mul_lt_mul_of_pos_left (lt_add_of_pos_left x⁻¹ zero_lt_one)
        (exponential.1 (-x⁻¹))).trans e
      rwa [← div_eq_mul_inv,div_lt_one px] at g
    exact (inc (neg_neg_of_pos (inv_pos.mpr px))).trans_le (by rw [at_zero]; exact le_of_not_gt k)
  have large : x < candidate x := by
    have e := tangent px.ne
    rw [at_zero,one_mul,sub_zero] at e
    exact (lt_add_of_pos_left x zero_lt_one).trans e
  letI : Nonempty L := ⟨⟨⟨_,F.neg_mem (F.inv_mem fx)⟩,small⟩⟩
  letI : Nonempty R := ⟨⟨⟨_,fx⟩,large⟩⟩
  letI : NoMaxOrder L := ⟨fun y => by
    obtain ⟨a,b⟩ := improve_left px y.property
    exact ⟨⟨⟨_,F.add_mem y.val.property (F.sub_mem F.one_mem
      (F.div_mem (ef _ y.val.property) fx))⟩,b⟩,a⟩⟩
  letI : NoMinOrder R := ⟨fun y => by
    obtain ⟨a,b⟩ := improve_right y.property
    exact ⟨⟨⟨_,F.add_mem y.val.property (F.sub_mem
      (F.div_mem fx (ef _ y.val.property)) F.one_mem)⟩,b⟩,a⟩⟩
  let A : Sides.{u} := ⟨Subtype.val '' L,Subtype.val '' R⟩
  have : Small.{u} A.L := by dsimp [A]; infer_instance
  have : Small.{u} A.R := by dsimp [A]; infer_instance
  obtain ⟨z,p,_⟩ := small_value (A := A) (by
    rintro _ ⟨a,l,rfl⟩ _ ⟨b,k,rfl⟩
    exact inc.lt_iff_lt.mp (lt_trans l k))
  have left (y : F) (m : y ∈ L) : y.val < z := p.1.1 _ ⟨y,m,rfl⟩
  have right (y : F) (m : y ∈ R) : z < y.val := p.1.2 _ ⟨y,m,rfl⟩
  have nz : z ∉ F := by
    intro g
    rcases lt_or_gt_of_ne (ne ⟨z,g⟩) with a|a
    · exact lt_irrefl z (left ⟨z,g⟩ a)
    exact lt_irrefl z (right ⟨z,g⟩ a)
  have s : First F z := by
    have sub : Initial (insert z (F : Set Surreal)) :=
      initial_insert i p (by rintro _ ⟨y,_,rfl⟩; exact y.property)
        (by rintro _ ⟨y,_,rfl⟩; exact y.property)
    intro t g
    exact (Set.mem_insert_iff.mp (sub z (Set.mem_insert _ _) t g.1)).resolve_left g.2
  have al : Approaches F z atTop (fun y : L => y.val.val) := by
    constructor
    · intro y g
      have m := (lt_or_gt_of_ne (ne y)).resolve_right (fun k => g.asymm (right _ k))
      exact eventually_gt_atTop (⟨y,m⟩ : L)
    · exact fun _ g => Eventually.of_forall fun y => (left _ y.property).trans g
  have ar : Approaches F z atBot (fun y : R => y.val.val) := by
    constructor
    · exact fun _ g => Eventually.of_forall fun y => g.trans (right _ y.property)
    · intro y g
      have m := (lt_or_gt_of_ne (ne y)).resolve_left (fun k => g.asymm (left _ k))
      exact eventually_lt_atBot (⟨y,m⟩ : R)
  exact ⟨z,.inr ⟨nz,image_prefix i r s nz ef px fx al ar (fun y => y.property) (fun y => y.property)⟩⟩

theorem onto : OntoPositive candidate.{u} := by
  intro x px
  let U := {y | Prior y x}
  have : Small.{u} U := predecessor_small x
  -- invFun is a total choice of left inverse on the image. There is no
  -- assumption that a positive predecessor belongs to that image.
  let S := insert x (logValue '' U)
  have : Small.{u} S := by unfold S; infer_instance
  obtain ⟨F,sm,inc,i,r,ef⟩ := field_for S
  obtain ⟨z,hz|⟨nz,hz⟩⟩ := preimage_prefix i r ef px (inc (Set.mem_insert _ _))
  · exact ⟨z,hz⟩
  refine ⟨z,?_⟩
  by_contra bad
  have k : candidate z ∈ U := ⟨hz,bad⟩
  have b := inc (Set.mem_insert_of_mem x (Set.mem_image_of_mem logValue k))
  rw [log_exp] at b
  exact nz b

theorem positive_inverse {x : Surreal.{u}} (px : 0 < x) :
    candidate (logValue x) = x ∧ ∀ y, candidate y = x → y = logValue x :=
  ⟨exp_log onto px,fun _ e => exponential.2.1.injective (e.trans (exp_log onto px).symm)⟩

end Dissertation.Phase2.Compounds.Exponential
