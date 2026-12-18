import SurrealAnalysis.Ranks.Ranks

/-! B092. The inverse is tested only on its declared domain. Extending
by zero is an encoding of that test, with no genetic assertion about
the extension. VR and BVR are the existing dissertation ranks. -/
noncomputable section
universe u
namespace Dissertation.Inverse
open Ordinal Dissertation.B060 Dissertation.SurdReview
open scoped Classical

def tree (T : Ordinal.{u}) : Set Surreal.{u} := {x | length x < T}

def restrictZero (D : Set Surreal.{u}) (r : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) :=
  if x ∈ D then r x else 0

structure InverseOn (D : Set Surreal.{u}) (f r : Surreal.{u} → Surreal.{u}) : Prop where
  into : ∀ x, f x ∈ D
  left : ∀ x, r (f x) = x
  right : ∀ y ∈ D, f (r y) = y

variable {D : Set Surreal.{u}} {f r : Surreal.{u} → Surreal.{u}} {T : Ordinal.{u}}

theorem partial_test (f : Surreal.{u} → Surreal.{u}) (γ a : Ordinal.{u}) :
    PVR f γ ≤ ↑a ↔ ∀ x, length x < eps γ → length (f x) < phi (a+1) γ :=
  ⟨fun h x hx => length_lt_of_rho_lt (height_fixed a γ) (partialBound_of_pvr_le h x hx),
   fun h => partial_le_of_bound fun x hx => (rho_le_length _).trans_lt (h x hx)⟩

theorem domain_test (D : Set Surreal.{u}) (r : Surreal.{u} → Surreal.{u}) (γ a : Ordinal.{u}) :
    PVR (restrictZero D r) γ ≤ ↑a ↔
      ∀ y ∈ D, length y < eps γ → length (r y) < phi (a+1) γ := by
  rw [partial_test]
  constructor
  · intro h y hy l
    simpa only [restrictZero,if_pos hy] using h y l
  · intro h y l
    unfold restrictZero
    split
    next hy => exact h y hy l
    next => rw [length_zero]; exact phi_pos (Ordinal.succ_pos _) _

theorem domain_preserves (D : Set Surreal.{u}) (r : Surreal.{u} → Surreal.{u}) (p : 0 < T) :
    Preserves (restrictZero D r) T ↔ ∀ y ∈ D, length y < T → length (r y) < T := by
  constructor
  · intro h y hy l
    simpa only [restrictZero,if_pos hy] using h y l
  · intro h y l
    unfold restrictZero
    split
    next hy => exact h y hy l
    next => rwa [length_zero]

theorem InverseOn.cover (i : InverseOn D f r) (U V : Ordinal.{u}) :
    (∀ y ∈ D, length y < U → length (r y) < V) ↔ D ∩ tree U ⊆ f '' tree V := by
  constructor
  · intro h y hy
    exact ⟨r y,h y hy.1 hy.2,i.right y hy.1⟩
  · intro h y hy l
    obtain ⟨x,hx,rfl⟩ := h (show y ∈ D ∩ tree U from ⟨hy,l⟩)
    rw [i.left]
    exact hx

theorem InverseOn.preimage_iff (i : InverseOn D f r) (γ a : Ordinal.{u}) :
    PVR (restrictZero D r) γ ≤ ↑a ↔ D ∩ tree (eps γ) ⊆ f '' tree (phi (a+1) γ) :=
  (domain_test D r γ a).trans (i.cover _ _)

theorem InverseOn.bvr_iff (i : InverseOn D f r) (a : Ordinal.{u}) :
    BVR (restrictZero D r) ≤ ↑a ↔
      ∀ γ, D ∩ tree (phi (a+1) γ) ⊆ f '' tree (phi (a+1) γ) := by
  rw [uniform_iff]
  exact forall_congr' fun γ =>
    (domain_preserves D r (phi_pos (Ordinal.succ_pos a) γ)).trans (i.cover _ _)

theorem zero_vr (f : Surreal.{u} → Surreal.{u}) :
    VR f = 0 ↔ ∀ γ, Preserves f (eps γ) := by
  rw [← show (⊥ : WithTop Ordinal.{u}) = 0 from rfl,← le_bot_iff]
  change VR f ≤ ↑(0 : Ordinal.{u}) ↔ _
  rw [vr_le_iff_bound]
  unfold Bound
  simp only [partial_zero_iff]
  exact ⟨fun h γ x hx => length_lt_of_rho_lt (eps_omega_fixed γ) (h γ x hx),
    fun h γ x hx => (rho_le_length _).trans_lt (h γ x hx)⟩

theorem zero_bvr (f : Surreal.{u} → Surreal.{u}) :
    BVR f = 0 ↔ ∀ γ, Preserves f (eps γ) := by
  change BVR f = ⊥ ↔ _
  rw [← le_bot_iff]
  simpa only [zero_add] using uniform_iff f 0

theorem InverseOn.image_iff (i : InverseOn D f r) (p : 0 < T) :
    Preserves f T ∧ Preserves (restrictZero D r) T ↔ f '' tree T = D ∩ tree T := by
  rw [domain_preserves D r p,i.cover]
  constructor
  · rintro ⟨h,k⟩
    refine Set.Subset.antisymm ?_ k
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨i.into x,h x hx⟩
  · intro h
    refine ⟨?_,h.ge⟩
    intro x hx
    exact (h.le (show f x ∈ f '' tree T from ⟨x,hx,rfl⟩)).2

theorem InverseOn.zero_iff (i : InverseOn D f r) :
    VR f = 0 ∧ VR (restrictZero D r) = 0 ↔
      ∀ γ, f '' tree (eps γ) = D ∩ tree (eps γ) := by
  rw [zero_vr,zero_vr,← forall_and]
  exact forall_congr' fun γ => i.image_iff (phi_pos zero_lt_one γ)

end Dissertation.Inverse
