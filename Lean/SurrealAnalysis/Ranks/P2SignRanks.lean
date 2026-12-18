import SurrealAnalysis.BirthdayFields.P2SignInverse

/-! Sharp pointwise algebra on both partial profiles, with the unbounded marker. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

abbrev Unary := Surreal.{u} → Surreal.{u}
abbrev Rank := WithTop Ordinal.{u}

variable (f g : Unary.{u}) (d a : Ordinal.{u})

theorem pvr_iff : PVR f d ≤ ↑a ↔
    ∀ x, length x < eps d → length (f x) < phi (a+1) d :=
  ⟨fun h x hx => length_lt_of_rho_lt (height_fixed a d) (partialBound_of_pvr_le h x hx),
   fun h => partial_le_of_bound fun x hx => (rho_le_length _).trans_lt (h x hx)⟩

theorem rankMax {x y z : WithTop Ordinal.{u}}
    (h : ∀ b : Ordinal.{u}, x ≤ ↑b → y ≤ ↑b → z ≤ ↑b) : z ≤ max x y := by
  cases e : max x y with
  | top => exact le_top
  | coe b => exact h b ((le_max_left _ _).trans e.le) ((le_max_right _ _).trans e.le)

theorem supMax {x y z : Ordinal.{u} → Rank.{u}}
    (h : ∀ b, z b ≤ max (x b) (y b)) : iSup z ≤ max (iSup x) (iSup y) :=
  iSup_le fun b => (h b).trans (max_le_max (le_iSup x b) (le_iSup y b))

def Closed (op : Surreal.{u} → Surreal.{u} → Surreal.{u}) :=
  ∀ ⦃T : Ordinal.{u}⦄, omega0 ^ T = T →
  ∀ ⦃x y⦄, length x < T → length y < T → length (op x y) < T

theorem sum_closed : Closed.{u} (· + ·) :=
  fun _ ht _ _ hx hy => (length_add_le _ _).trans_lt (nadd_lt_omega_fixed ht hx hy)

theorem product_closed : Closed.{u} (· * ·) :=
  fun _ ht _ _ hx hy => Facts.epsilon_mul ht hx hy

theorem fixed_max {op} (h : Closed.{u} op) :
    PVR (fun x => op (f x) (g x)) d ≤ max (PVR f d) (PVR g d) := by
  apply rankMax
  intro b hf hg
  exact (pvr_iff _ _ _).mpr fun x hx => h (height_fixed b d)
    ((pvr_iff f d b).mp hf x hx) ((pvr_iff g d b).mp hg x hx)

theorem tail_max {op} (h : Closed.{u} op) :
    PBVR (fun x => op (f x) (g x)) d ≤ max (PBVR f d) (PBVR g d) := by
  apply rankMax
  intro b hf hg
  exact (tail_iff _ _ _).mpr fun c hc x hx => h (height_fixed c d)
    ((tail_iff f d b).mp hf c hc x hx) ((tail_iff g d b).mp hg c hc x hx)

theorem addPVR : PVR (f+g) d ≤ max (PVR f d) (PVR g d) := fixed_max f g d sum_closed

theorem addPBVR : PBVR (f+g) d ≤ max (PBVR f d) (PBVR g d) := tail_max f g d sum_closed

theorem addBVR : BVR (f+g) ≤ max (BVR f) (BVR g) := supMax (addPBVR f g)

theorem mulPVR : PVR (f*g) d ≤ max (PVR f d) (PVR g d) := fixed_max f g d product_closed

theorem mulVR : VR (f*g) ≤ max (VR f) (VR g) := supMax (mulPVR f g)

theorem mulPBVR : PBVR (f*g) d ≤ max (PBVR f d) (PBVR g d) := tail_max f g d product_closed

theorem mulBVR : BVR (f*g) ≤ max (BVR f) (BVR g) := supMax (mulPBVR f g)

theorem negPVR : PVR (-f) d = PVR f d := by
  apply rank_ext
  intro b
  simp only [pvr_iff,Pi.neg_apply,length_neg]

theorem negPBVR : PBVR (-f) d = PBVR f d := by
  apply rank_ext
  intro b
  simp only [tail_iff,Preserves,Pi.neg_apply,length_neg]

theorem negBVR : BVR (-f) = BVR f := by simp only [BVR,negPBVR]

theorem compPBVR : PBVR (f ∘ g) d ≤ max (PBVR f d) (PBVR g d) := by
  apply rankMax
  intro b hf hg
  exact (tail_iff _ _ _).mpr fun c hc => preserves_comp
    ((tail_iff f d b).mp hf c hc) ((tail_iff g d b).mp hg c hc)

theorem compBVR : BVR (f ∘ g) ≤ max (BVR f) (BVR g) := supMax (compPBVR f g)

theorem bounded_iff :
    (∃ b : Ordinal.{u}, BVR f ≤ ↑b) ↔ ∃ b : Ordinal.{u}, VR f ≤ ↑b := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,(bridge f).1.trans h⟩
  · rintro ⟨b,h⟩
    refine ⟨b+1,(bridge f).2.trans ?_⟩
    rw [WithTop.coe_add,WithTop.coe_one]
    exact add_le_add_right h _

theorem family_invariant {I : Type u} (F : I → Unary.{u}) (h : ∀ i, BVR (F i) ≤ ↑a) :
    ∀ b i, Preserves (F i) (phi (a+1) b) :=
  fun b i => (uniform_iff _ _).mp (h i) b

end Dissertation.Phase2.Signs.Ranks
