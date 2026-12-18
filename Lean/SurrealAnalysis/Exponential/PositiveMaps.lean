import SurrealAnalysis.Preimages.ShiftRanks
import SurrealAnalysis.ExponentTheory.GroundDiagram
import SurrealAnalysis.Cuts.BirthdayCuts

/-! B122. The premises are the canonical representations, not length
or rank bounds. Use the actual omega map and its dyadic parts. Only
the image and the proper-interval example need inverse identities.
Proposition 23 uses the cited positive-logarithm closure separately. -/
noncomputable section
universe u
namespace Dissertation.Inverse
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.B025
open Dissertation.B047 Dissertation.LeaderGraph
open Dissertation.GroundDiagram (PositiveCuts reciprocal_index)
open Dissertation.ExpDiagram (increasing Relation)

def positives : Set Surreal.{u} := {x | 0 < x}
variable {h g : Surreal.{u} → Surreal.{u}}

/-- The birthday budget may be a limit of option birthdays. -/
theorem cut_bound {A : Sides.{u}} {x : Surreal.{u}} (p : Presents A x)
    (T : Ordinal.{u}) (l : ∀ y ∈ A.L, length y < T) (r : ∀ y ∈ A.R, length y < T) :
    length x ≤ T := by
  letI := stage_small A.L T l
  letI := stage_small A.R T r
  let L := (equivShrink.{u} A.L).symm
  let R := (equivShrink.{u} A.R).symm
  refine birth_of_simplest (fun i => (L i).val) (fun j => (R j).val) x
    (fun i j => separated p.1 _ (L i).property _ (R j).property) ?_ T
    (fun i => l _ (L i).property) (fun j => r _ (R j).property)
  intro t hl hr
  apply p.2
  constructor
  · intro a ha
    obtain ⟨i,e⟩ := L.surjective ⟨a,ha⟩
    simpa only [e] using hl i
  · intro a ha
    obtain ⟨i,e⟩ := R.surjective ⟨a,ha⟩
    simpa only [e] using hr i

/-- Gonshor 10.12, with the coinitial dyadic upper family as in ADH 3.1. -/
def HCut (h : Surreal.{u} → Surreal.{u}) :=
  ∀ x : Surreal.{u}, Presents
    ⟨insert 0 (h '' (canonical x).L),
      (h '' (canonical x).R) ∪ Set.range (fun n : ℕ => Surreal.powHalf n * omegaMap x)⟩ (h x)

theorem g_length (c : PositiveCuts g) (x : Surreal.{u}) (p : 0 < x) :
    length (g x) ≤ length x + 1 := by
  have step (a : Ordinal.{u}) : ∀ y, length y = a → 0 < y → length (g y) ≤ a + 1 := by
    induction a using Ordinal.induction with
    | h a ih =>
      intro y e py
      obtain ⟨b,hb,hy⟩ := c y py
      have short (t : Surreal.{u}) (pt : 0 < t) (s : Prior t y) :
          length (g t) < a + 1 :=
        (ih _ ((prior_shorter s).trans_eq e) t rfl pt).trans_lt
          (Order.succ_lt_succ ((prior_shorter s).trans_eq e))
      apply cut_bound hy
      · rintro z (hz|⟨t,ht,pt,rfl⟩)
        · rw [Set.mem_singleton_iff.mp hz]
          exact (leader_bound hb).1.trans_lt ((leader_bound hb).2.trans_lt
            (e.trans_lt (Order.lt_succ _)))
        · exact short t pt ht.1
      · rintro _ ⟨t,ht,rfl⟩
        exact short t (py.trans ht.2) ht.1
  exact step _ x rfl p

theorem h_positive (c : HCut h) (x : Surreal.{u}) : 0 < h x :=
  (c x).1.1 0 (Set.mem_insert _ _)

theorem h_length (c : HCut h) (x : Surreal.{u}) :
    length (h x) ≤ omega0 ^ (length x + 1) := by
  have step (a : Ordinal.{u}) : ∀ y, length y = a → length (h y) ≤ omega0 ^ (a+1) := by
    induction a using Ordinal.induction with
    | h a ih =>
      intro y e
      have short (t : Surreal.{u}) (s : Prior t y) : length (h t) < omega0 ^ (a+1) :=
        (ih _ ((prior_shorter s).trans_eq e) t rfl).trans_lt
          ((isNormal_opow one_lt_omega0).strictMono
            (Order.succ_lt_succ ((prior_shorter s).trans_eq e)))
      apply cut_bound (c y)
      · rintro _ (rfl|⟨t,ht,rfl⟩)
        · rw [length_zero]; exact opow_pos _ omega0_pos
        · exact short t ht.1
      · rintro _ (⟨t,ht,rfl⟩|⟨n,rfl⟩)
        · exact short t ht.1
        · exact part_small (d := (onto y).choose) ((omega_upper y).trans_lt
            ((isNormal_opow one_lt_omega0).strictMono (e.trans_lt (Order.lt_succ a)))) n
  exact step _ x rfl

theorem g_closed (c : PositiveCuts g) (γ : Ordinal.{u}) :
    Preserves (restrictZero positives g) (eps γ) :=
  (domain_preserves _ _ (phi_pos zero_lt_one γ)).mpr fun x hx l =>
    (g_length c x hx).trans_lt ((eps_limit γ).succ_lt l)

theorem h_closed (c : HCut h) (γ : Ordinal.{u}) : Preserves h (eps γ) :=
  fun x hx => (h_length c x).trans_lt
    (((isNormal_opow one_lt_omega0).strictMono ((eps_limit γ).succ_lt hx)).trans_eq
      (eps_omega_fixed γ))

theorem h_ranks (c : HCut h) : VR h = 0 ∧ BVR h = 0 :=
  ⟨(zero_vr _).mpr (h_closed c),(zero_bvr _).mpr (h_closed c)⟩

theorem g_ranks (c : PositiveCuts g) :
    VR (restrictZero positives g) = 0 ∧ BVR (restrictZero positives g) = 0 :=
  ⟨(zero_vr _).mpr (g_closed c),(zero_bvr _).mpr (g_closed c)⟩

theorem positive_image (ch : HCut h) (cg : PositiveCuts g) (i : InverseOn positives h g)
    (γ : Ordinal.{u}) : h '' tree (eps γ) = positives ∩ tree (eps γ) :=
  i.zero_iff.mp ⟨(h_ranks ch).1,(g_ranks cg).1⟩ γ

/-- The exponential identity involving g is used only at positive arguments.
The other identity, involving h, has no input restriction. -/
theorem inverse_from_exp {e : Surreal.{u} → Surreal.{u}} (inj : Function.Injective e)
    (ch : HCut h) (eg : Relation e g)
    (eh : ∀ x, e (omegaMap (h x)) = omegaMap (omegaMap x)) :
    InverseOn positives h g := by
  refine ⟨h_positive ch,?_,?_⟩
  · intro x
    exact increasing.injective (increasing.injective
      ((eg _ (h_positive ch x)).symm.trans (eh x)))
  · intro y py
    exact increasing.injective (inj ((eh (g y)).trans (eg y py).symm))

theorem proper_inverse (i : InverseOn positives h g) :
    InverseOn positives (h ∘ forward) (backward ∘ g) := by
  refine ⟨fun x => i.into (forward x),?_,?_⟩
  · intro x
    simp only [Function.comp_apply,i.left,(inverse_identities x).1]
  · intro y py
    simp only [Function.comp_apply,(inverse_identities (g y)).2,i.right y py]

theorem proper_target (cg : PositiveCuts g) :
    (backward ∘ g) (omegaMap (-1)) = E := by
  rw [Function.comp_apply,reciprocal_index cg,backward_zero]

theorem proper_ranks (ch : HCut h) (cg : PositiveCuts g) :
    VR (h ∘ forward) = 0 ∧ BVR (h ∘ forward) = 0 ∧
    VR (restrictZero positives (backward ∘ g)) = 1 ∧
    BVR (restrictZero positives (backward ∘ g)) = 1 := by
  have f (γ : Ordinal.{u}) := preserves_comp (h_closed ch γ) (forward_preserves (eps_limit γ))
  refine ⟨(zero_vr _).mpr f,(zero_bvr _).mpr f,?_⟩
  let r := restrictZero positives (backward ∘ g)
  have upper : BVR r ≤ 1 := by
    apply (uniform_iff _ 1).mpr
    intro γ
    rw [show (1 : Ordinal.{u})+1 = 2 by norm_num]
    change Preserves r (zeta γ)
    have fix : eps (zeta γ) = zeta γ := phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) _
    have k := g_closed cg (zeta γ)
    rw [fix] at k
    have p := phi_pos (by norm_num : (0 : Ordinal.{u}) < 2) γ
    apply (domain_preserves _ _ p).mpr
    intro y hy l
    exact level_one γ _ ((domain_preserves _ _ p).mp k y hy l)
  have lower : 1 ≤ VR r := by
    have fail : VR r ≠ 0 := by
      intro he
      have t := (zero_vr r).mp he 0
      have small : length (-1 : Surreal.{u}) < eps 0 := by
        rw [length_neg,← emb_unit,length_ordinal]; exact one_lt_phi zero_lt_one _
      have hl := (omega_upper (-1 : Surreal.{u})).trans_lt
        (((isNormal_opow one_lt_omega0).strictMono small).trans_eq (eps_omega_fixed 0))
      have k := (domain_preserves _ _ (phi_pos zero_lt_one 0)).mp t _
        (show omegaMap (-1) ∈ positives from (onto _).choose.pos) hl
      rw [proper_target cg,length_E] at k
      exact lt_irrefl _ k
    cases e : VR r with
    | top => exact le_top
    | coe a =>
      have p : 0 < a := lt_of_le_of_ne (Ordinal.zero_le _) (fun h0 => fail (e.trans
        (congrArg (fun b : Ordinal.{u} => (↑b : WithTop Ordinal.{u})) h0.symm)))
      exact WithTop.coe_le_coe.mpr (Order.one_le_iff_pos.mpr p)
  exact ⟨((bridge r).1.trans upper).antisymm lower,upper.antisymm (lower.trans (bridge r).1)⟩

/-- Proposition 23. The only premise is logarithm closure at positive
arguments on each epsilon tree. The monomial map is the B050 construction. -/
theorem log_omega {L : Surreal.{u} → Surreal.{u}}
    (cl : ∀ γ x, 0 < x → length x < eps γ → length (L x) < eps γ) :
    VR (restrictZero positives L) = 0 ∧ BVR (restrictZero positives L) = 0 ∧
    VR (L ∘ omegaMap) = 0 ∧ BVR (L ∘ omegaMap) = 0 := by
  have l (γ : Ordinal.{u}) : Preserves (restrictZero positives L) (eps γ) :=
    (domain_preserves _ _ (phi_pos zero_lt_one γ)).mpr (cl γ)
  have m (γ : Ordinal.{u}) : Preserves (L ∘ omegaMap) (eps γ) :=
    fun x hx => cl γ _ (onto x).choose.pos ((omega_upper x).trans_lt
      (((isNormal_opow one_lt_omega0).strictMono hx).trans_eq (eps_omega_fixed γ)))
  exact ⟨(zero_vr _).mpr l,(zero_bvr _).mpr l,(zero_vr _).mpr m,(zero_bvr _).mpr m⟩

theorem exp_image {e L : Surreal.{u} → Surreal.{u}} (i : InverseOn positives e L)
    (ce : ∀ γ, Preserves e (eps γ))
    (cl : ∀ γ x, 0 < x → length x < eps γ → length (L x) < eps γ) (γ : Ordinal.{u}) :
    e '' tree (eps γ) = positives ∩ tree (eps γ) :=
  i.zero_iff.mp ⟨(zero_vr _).mpr ce,(log_omega cl).1⟩ γ

end Dissertation.Inverse
