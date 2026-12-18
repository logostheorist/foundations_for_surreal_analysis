import SurrealAnalysis.Surds.SurdReview

/-! Split the original growth ranks and the tail preservation ranks.
The supremum of the empty failure family is bottom (ordinal zero).
Unbounded failures have supremum top. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060

def PBVR (f : Surreal.{u} → Surreal.{u}) (g : Ordinal.{u}) : WithTop Ordinal.{u} :=
  ⨆ b : Ordinal.{u}, ⨆ (_ : ¬ Preserves f (phi (b+1) g)), (↑(b+1) : WithTop Ordinal.{u})

def BVR (f : Surreal.{u} → Surreal.{u}) : WithTop Ordinal.{u} :=
  ⨆ g, PBVR f g

variable (f : Surreal.{u} → Surreal.{u}) (g a : Ordinal.{u})

theorem tail_iff : PBVR f g ≤ ↑a ↔ ∀ b ≥ a, Preserves f (phi (b+1) g) := by
  simp only [PBVR,iSup_le_iff,WithTop.coe_le_coe,Ordinal.add_one_eq_succ,
    Order.succ_le_iff]
  constructor
  · exact fun h b l => by_contra fun bad => (h b bad).not_le l
  · exact fun h b bad => lt_of_not_ge fun l => bad (h b l)

theorem uniform_iff : BVR f ≤ ↑a ↔ ∀ g, Preserves f (phi (a+1) g) := by
  simp only [BVR,iSup_le_iff,tail_iff]
  refine ⟨fun h g => h g a le_rfl,?_⟩
  intro h g b l
  rcases l.eq_or_lt with rfl|lt
  · exact h g
  have e : a+1 < b+1 := Order.succ_lt_succ lt
  simpa only [phi_fixed e] using h (phi (b+1) g)

theorem rank_ext {x y : WithTop Ordinal.{u}} (h : ∀ a : Ordinal.{u}, x ≤ ↑a ↔ y ≤ ↑a) :
    x = y := by
  apply le_antisymm
  · cases y with
    | top => exact le_top
    | coe a => exact (h a).mpr le_rfl
  · cases x with
    | top => exact le_top
    | coe a => exact (h a).mp le_rfl

theorem split_pvr : PVR f g = max (PVR (majorant ∘ f) g) (PVR (deficit ∘ f) g) := by
  have test (k : Surreal.{u} → Surreal.{u}) (b : Ordinal.{u}) :
      PVR k g ≤ ↑b ↔ PartialBound k g b := ⟨partialBound_of_pvr_le,partial_le_of_bound⟩
  apply rank_ext
  intro b
  rw [max_le_iff,test,test,test]
  exact split_test f (eps g) _ (height_fixed b g)

theorem split_pbvr : PBVR f g = max (PBVR (majorant ∘ f) g) (PBVR (deficit ∘ f) g) := by
  apply rank_ext
  intro b
  simp only [max_le_iff,tail_iff,split_preserves f,forall_and]

theorem split_bvr : BVR f = max (BVR (majorant ∘ f)) (BVR (deficit ∘ f)) := by
  apply rank_ext
  intro b
  simp only [max_le_iff,uniform_iff,split_preserves f,forall_and]

theorem partial_bridge : PVR f g ≤ PBVR f g := by
  cases h : PBVR f g with
  | top => exact le_top
  | coe b =>
    apply partial_le_of_bound
    intro x hx
    have he : eps g ≤ phi (b+1) g := phi_index_mono g (Order.one_le_iff_pos.mpr (Ordinal.succ_pos b))
    exact (rho_le_length _).trans_lt ((tail_iff f g b).mp h.le b le_rfl x (hx.trans_le he))

theorem bridge : VR f ≤ BVR f ∧ BVR f ≤ VR f + 1 := by
  refine ⟨iSup_mono (partial_bridge f),?_⟩
  cases h : VR f with
  | top => simp
  | coe b =>
    have l := (uniform_iff f (b+1)).mpr (commonCutoff_preserved (bound_of_vr_le h.le))
    simpa only [WithTop.coe_add,WithTop.coe_one] using l

theorem cut_ranks (O : Surreal.{u} → Set Surreal.{u})
    (birth : ∀ x T, (∀ z ∈ O x, length z < T) → length (f x) ≤ T)
    (closed : ∀ x g, length x < phi (a+1) g →
      (∀ y, length y < length x → length (f y) < phi (a+1) g) →
      ∀ z ∈ O x, length z < phi (a+1) g) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑(a+1) :=
  ⟨(bridge f).1,(uniform_iff _ _).mpr (cut_step f O a birth closed)⟩

end Dissertation.SurdReview
