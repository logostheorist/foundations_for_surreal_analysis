import SurrealAnalysis.Ranks.P2SignProfiles
import SurrealAnalysis.Ranks.P2SignFamilies

/-! The ordinal hierarchy from any normal base and the two calibration
theorems under the stated hypotheses on the surreal extension. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

variable (F : Ordinal.{u} → Ordinal.{u}) (a b c d : Ordinal.{u})

def hierarchy (i : Ordinal.{u}) : Ordinal.{u} → Ordinal.{u} :=
  if i = 0 then F else derivBFamily i (fun j _ => hierarchy j)
termination_by i
decreasing_by assumption

theorem hierarchy_normal (h : IsNormal F) : IsNormal (hierarchy F a) := by
  rw [hierarchy]
  split
  · exact h
  · exact isNormal_derivBFamily _

theorem hierarchy_enum (h : IsNormal F) (p : 0 < a) :
    hierarchy F a = enumOrd (⋂ i, ⋂ (_ : i < a), Function.fixedPoints (hierarchy F i)) := by
  rw [hierarchy,if_neg p.ne']
  exact derivBFamily_eq_enumOrd (fun i _ => hierarchy_normal F i h)

theorem hierarchy_phi : hierarchy (omega0 ^ ·) a = phi a := by
  induction a using Ordinal.induction with
  | h a ih =>
    rw [hierarchy,phi]
    split
    · rfl
    apply congrArg (derivBFamily a)
    funext i hi
    exact ih i hi

theorem hierarchy_compare (h : IsNormal F) :
    hierarchy F a b < hierarchy F c d ↔
    (a = c ∧ b < d) ∨ (a < c ∧ b < hierarchy F c d) ∨
      (a > c ∧ hierarchy F a b < d) := by
  have fixed (i j x : Ordinal.{u}) (hij : i < j) :
      hierarchy F i (hierarchy F j x) = hierarchy F j x := by
    have p : hierarchy F j = derivBFamily j (fun b _ => hierarchy F b) := by
      rw [hierarchy,if_neg ((Ordinal.zero_le _).trans_lt hij).ne']
    rw [p]
    exact derivBFamily_fp (i := i) (hi := hij) (hierarchy_normal F i h) x
  rcases lt_trichotomy a c with l|e|g
  · have k := (hierarchy_normal F a h).strictMono.lt_iff_lt (a := b)
      (b := hierarchy F c d)
    rw [fixed _ _ _ l] at k
    simp only [l.ne,l,l.asymm,gt_iff_lt,or_false,false_and,true_and,false_or,k]
  · subst c
    simp only [lt_self_iff_false,gt_iff_lt,true_and,false_and,or_false,
      (hierarchy_normal F a h).strictMono.lt_iff_lt]
  · have k := (hierarchy_normal F c h).strictMono.lt_iff_lt (a := hierarchy F a b) (b := d)
    rw [fixed _ _ _ g] at k
    simp only [g.ne',g,g.asymm,gt_iff_lt,false_and,true_and,false_or,k]

theorem bvr_zero_iff (f : Unary.{u}) : BVR f = 0 ↔ ∀ k, Preserves f (eps k) := by
  rw [show BVR f = 0 ↔ BVR f ≤ ↑(0 : Ordinal.{u}) from
    ⟨fun h => h.le,fun h => le_antisymm h bot_le⟩,uniform_iff,zero_add]

theorem vr_zero_iff (f : Unary.{u}) : VR f = 0 ↔ ∀ k, Preserves f (eps k) :=
  ⟨fun h => (bvr_zero_iff f).mp (le_antisymm (zero_bridge f h.le) bot_le),fun h =>
    le_antisymm ((bridge f).1.trans_eq ((bvr_zero_iff f).mpr h)) bot_le⟩

theorem rank_zero (f : Unary.{u}) (h : ∀ k, Preserves f (eps k)) :
    BVR f = 0 ∧ VR f = 0 := ⟨(bvr_zero_iff f).mpr h,(vr_zero_iff f).mpr h⟩

theorem id_zero : BVR (id : Unary.{u}) = 0 ∧ VR (id : Unary.{u}) = 0 :=
  rank_zero _ fun _ _ h => h

theorem neg_zero : BVR (Neg.neg : Unary.{u}) = 0 ∧ VR (Neg.neg : Unary.{u}) = 0 :=
  rank_zero _ fun _ _ h => (length_neg _).trans_lt h

theorem omega_zero : BVR omegaMap.{u} = 0 ∧ VR omegaMap.{u} = 0 :=
  rank_zero _ fun k x h =>
    (omega_upper x).trans_lt (((isNormal_opow one_lt_omega0).strictMono h).trans_eq
      (eps_omega_fixed k))

variable {f : Unary.{u}}

def BirthdayBound (a : Ordinal.{u}) (f : Unary.{u}) :=
  ∀ x, length (f x) ≤ phi a (length x)

def Agrees (a : Ordinal.{u}) (f : Unary.{u}) :=
  ∀ k, f (toSurreal k) = toSurreal (phi a k)

theorem upper (h : BirthdayBound a f) : BVR f ≤ ↑a := by
  apply (uniform_iff _ _).mpr
  exact fun k x hx => (h x).trans_lt
    (((phi_normal a).strictMono hx).trans_eq (phi_fixed (lt_succ a) _))

theorem lower (h : Agrees a f) : ↑a ≤ PVR f 0 := by
  rw [← vr_profile]
  apply WithTop.coe_le_coe.mpr
  apply le_of_not_gt
  intro l
  have k := (pvr_iff f 0 (vProfile f 0)).mp (vr_profile f 0).ge
    (toSurreal 0) (by rw [length_ordinal]; exact phi_pos zero_lt_one 0)
  rw [h,length_ordinal] at k
  exact k.not_le (phi_index_mono 0 (succ_le_iff.mpr l))

theorem calibration (h : BirthdayBound a f) (g : Agrees a f) :
    (VR f = ↑a ∧ PVR f 0 = ↑a ∧ ∀ k, PVR f k ≤ ↑a) ∧
    (BVR f = ↑a ∧ PBVR f 0 = ↑a ∧ ∀ k, PBVR f k ≤ ↑a) := by
  have l := lower a g
  have hB := upper a h
  have hV := (bridge f).1.trans hB
  have v := iSup_le_iff.mp hV
  have t := iSup_le_iff.mp hB
  have m := l.trans (partial_bridge f 0)
  exact ⟨⟨le_antisymm hV (l.trans (le_iSup _ 0)),le_antisymm (v 0) l,v⟩,
    ⟨le_antisymm hB (m.trans (le_iSup _ 0)),le_antisymm (t 0) m,t⟩⟩

theorem epsilon_profile (h : BirthdayBound 1 f) (g : Agrees 1 f) :
    PVR f H = 0 ∧ PVR f 0 = 1 := by
  refine ⟨le_antisymm ?_ bot_le,(calibration 1 h g).1.2.1⟩
  apply (pvr_iff f H 0).mpr
  intro x hx
  rw [eps_H] at hx
  rw [zero_add]
  exact (h x).trans_lt ((phi_normal _).strictMono hx)

end Dissertation.Phase2.Signs.Ranks
