import SurrealAnalysis.Ranks.P2SignPolynomial
import SurrealAnalysis.Ranks.P2SignConstants

/-! Unary terms, indexed by actual names at the small universe. Every
interpretation compiles to the broader B050 closure. In the reverse
direction we require only inclusion of the actual generators. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview


inductive Code (I : Type u) : Type u
  | var
  | zero
  | one
  | gen (i : I)
  | add (s t : Code I)
  | sub (s t : Code I)
  | mul (s t : Code I)
  | comp (s t : Code I)

variable {I : Type u} (F : I → Unary.{u})

def value : Code I → Unary.{u}
  | .var => id
  | .zero => fun _ => 0
  | .one => fun _ => 1
  | .gen i => F i
  | .add s t => value s + value t
  | .sub s t => value s - value t
  | .mul s t => value s * value t
  | .comp s t => value s ∘ value t

theorem compiled (t : Code I) : Generated F (value F t) := by
  induction t with
  | var => exact Built.coord 0
  | zero => exact Built.zero
  | one => exact Built.one
  | gen i => exact include_generator F i
  | add _ _ l r => exact Built.add l r
  | sub _ _ l r => exact Built.sub l r
  | mul _ _ l r => exact Built.mul l r
  | comp s t l r => exact built_substitution l (fun _ => liftOne (value F t)) (fun _ => r)

def closureRank (r : Unary.{u} → Rank.{u}) := ⨆ t, r (value F t)

theorem gen_lower (r : Unary.{u} → Rank.{u}) : (⨆ i, r (F i)) ≤ closureRank F r :=
  iSup_le fun i => le_iSup (fun t => r (value F t)) (Code.gen i)

theorem bvr_closure : closureRank F BVR = ⨆ i, BVR (F i) := by
  refine le_antisymm ?_ (gen_lower _ _)
  rw [← family_bvr F Facts.fieldTrees]
  exact iSup_le fun t => le_iSup (fun f : {f // Generated F f} => BVR f.val)
    ⟨_,compiled F t⟩

theorem bvr_term (t : Code I) : BVR (value F t) ≤ ⨆ i, BVR (F i) :=
  (le_iSup (fun s => BVR (value F s)) t).trans_eq (bvr_closure F)

def power (t : Code I) : ℕ → Code I
  | 0 => .one
  | n+1 => .mul (power t n) t

theorem power_eq (t : Code I) (n : ℕ) : value F (power t n) = value F t ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [power,value,ih,pow_succ]

theorem bvr_power (t : Code I) (n : ℕ) : BVR (value F t ^ n) ≤ ⨆ i, BVR (F i) := by
  rw [← power_eq]
  exact bvr_term F _

variable {M : Ordinal.{u}}

theorem vr_term (h : ∀ i, VR (F i) ≤ ↑M) (t : Code I) :
    VR (value F t) ≤ ↑(M+1) := by
  refine (bridge _).1.trans ((bvr_term F t).trans (iSup_le fun i => ?_))
  rw [WithTop.coe_add,WithTop.coe_one]
  exact (bridge _).2.trans (add_le_add_right (h i) _)

theorem zero_bridge (f : Unary.{u}) (h : VR f ≤ 0) : BVR f ≤ 0 := by
  rw [← WithTop.coe_zero,uniform_iff]
  intro d x hx
  rw [zero_add] at hx ⊢
  have k := (pvr_iff f d 0).mp ((le_iSup (PVR f) d).trans h)
  rw [zero_add] at k
  exact k x hx

theorem vr_term_zero (h : ∀ i, VR (F i) ≤ 0) (t : Code I) : VR (value F t) = 0 :=
  le_antisymm ((bridge _).1.trans
    ((bvr_term F t).trans (iSup_le fun i => zero_bridge _ (h i)))) bot_le

theorem vr_closure (h : (⨆ i, VR (F i)) = ↑M) :
    ↑M ≤ closureRank F VR ∧ closureRank F VR ≤ ↑(M+1) :=
  ⟨h.ge.trans (gen_lower F _),iSup_le (vr_term F (fun i =>
    (le_iSup (fun j => VR (F j)) i).trans_eq h))⟩

theorem vr_closure_zero (h : (⨆ i, VR (F i)) = 0) : closureRank F VR = 0 :=
  le_antisymm (iSup_le fun t => (vr_term_zero F (fun i =>
    (le_iSup (fun j => VR (F j)) i).trans_eq h) t).le) bot_le

theorem vr_comp_bound {f g : Unary.{u}} {a b : Ordinal.{u}}
    (l : VR f ≤ ↑a) (r : VR g ≤ ↑b) : VR (f ∘ g) ≤ ↑(max a b+1) :=
  vr_le_of_bound (bound_comp_max_add_one (bound_of_vr_le l) (bound_of_vr_le r))

theorem family_sharp :
    ∃ G : ULift.{u} Bool → Unary.{u}, (⨆ i, VR (G i)) = 1 ∧ closureRank G VR = 2 := by
  let G : ULift.{u} Bool → Unary.{u} := fun i => if i.down then p else q
  have h : (⨆ i, VR (G i)) = 1 := by
    apply le_antisymm
    · exact iSup_le fun i => by rcases i with ⟨_|_⟩ <;> simp [G,vr_p,vr_q]
    · exact vr_p.ge.trans (le_iSup (fun i => VR (G i)) ⟨true⟩)
  refine ⟨G,h,le_antisymm ?_ ?_⟩
  · have l := (vr_closure G (M := 1) h).2
    simpa only [WithTop.coe_add,WithTop.coe_one,one_add_one_eq_two] using l
  exact vr_composite.ge.trans (le_iSup (fun t => VR (value G t))
    (Code.comp (.gen ⟨false⟩) (.gen ⟨true⟩)))

end Dissertation.Phase2.Signs.Ranks
