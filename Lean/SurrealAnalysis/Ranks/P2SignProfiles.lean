import SurrealAnalysis.Ranks.P2SignRanks

/-! The ordinal and unbounded-marker alternatives, including a proper-length
subsequence dichotomy. Here "set" means small in the ordinal universe. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

variable (f : Unary.{u}) (d a : Ordinal.{u})

theorem succ_iff (r : WithTop Ordinal.{u}) :
    ↑(a+1) ≤ r ↔ ¬ r ≤ ↑a := by
  cases r with
  | top => simp
  | coe b => rw [WithTop.coe_le_coe,WithTop.coe_le_coe,not_le,Ordinal.add_one_eq_succ,succ_le_iff]

theorem limit_iff (ha : a.IsLimit) (r : WithTop Ordinal.{u}) :
    ↑a ≤ r ↔ ∀ b < a, (↑b : Rank.{u}) ≤ r := by
  refine ⟨fun h _ hb => le_trans (WithTop.coe_le_coe.mpr hb.le) h,?_⟩
  cases r with
  | top => exact fun _ => le_top
  | coe c =>
    intro h
    rw [WithTop.coe_le_coe]
    exact le_of_not_gt fun t => (lt_succ c).not_le (WithTop.coe_le_coe.mp (h _ (ha.succ_lt t)))

theorem bvr_succ :
    ↑(a+1) ≤ PBVR f d ↔ ∃ b ≥ a, ∃ x, length x < phi (b+1) d ∧ phi (b+1) d ≤ length (f x) := by
  rw [succ_iff,tail_iff]
  unfold Preserves
  push_neg
  rfl

theorem vr_succ :
    ↑(a+1) ≤ PVR f d ↔ ∃ x, length x < eps d ∧ phi (a+1) d ≤ rho (f x) := by
  rw [succ_iff,show PVR f d ≤ ↑a ↔ PartialBound f d a from
    ⟨partialBound_of_pvr_le,partial_le_of_bound⟩]
  unfold PartialBound
  push_neg
  rfl

theorem pbvr_min (h : PBVR f d = ↑a) :
    IsLeast {b | ∀ k ≥ b, Preserves f (phi (k+1) d)} a := by
  refine ⟨(tail_iff f d a).mp h.le,?_⟩
  intro b hb
  exact WithTop.coe_le_coe.mp (h.ge.trans ((tail_iff f d b).mpr hb))

theorem bvr_min (h : BVR f = ↑a) :
    IsLeast {b | ∀ k, Preserves f (phi (b+1) k)} a := by
  refine ⟨(uniform_iff f a).mp h.le,?_⟩
  intro b hb
  exact WithTop.coe_le_coe.mp (h.ge.trans ((uniform_iff f b).mpr hb))

theorem pvr_min (h : PVR f d = ↑a) :
    IsLeast {b | ∀ x, length x < eps d → length (f x) < phi (b+1) d} a := by
  refine ⟨(pvr_iff f d a).mp h.le,?_⟩
  intro b hb
  exact WithTop.coe_le_coe.mp (h.ge.trans ((pvr_iff f d b).mpr hb))

theorem pvr_ordinal : PVR f d < ⊤ := by
  let A := {x : Surreal.{u} | length x < eps d}
  letI : Small.{u} A := Dissertation.B025.stage_small A (eps d) fun _ h => h
  let b := ⨆ x : A, length (f x.val)
  apply lt_of_le_of_lt _ (WithTop.coe_lt_top b)
  apply (pvr_iff _ _ _).mpr
  intro x hx
  have h := Ordinal.le_iSup (fun t : A => length (f t.val)) ⟨x,hx⟩
  exact (h.trans_lt (lt_succ b)).trans_le
    ((index_bound _).trans ((phi_normal _).monotone (Ordinal.zero_le d)))

theorem pbvr_ordinal (h : BVR f < ⊤) : PBVR f d < ⊤ :=
  (le_iSup (PBVR f) d).trans_lt h

def asOrdinal {r : Rank.{u}} (h : r < ⊤) := (WithTop.ne_top_iff_exists.mp h.ne).choose

theorem asOrdinal_eq {r : Rank.{u}} (h : r < ⊤) : ↑(asOrdinal h) = r :=
  (WithTop.ne_top_iff_exists.mp h.ne).choose_spec

def vProfile (d : Ordinal.{u}) := asOrdinal (pvr_ordinal f d)
def bProfile (h : ∀ d, PBVR f d < ⊤) (d : Ordinal.{u}) := asOrdinal (h d)

theorem vr_profile : ↑(vProfile f d) = PVR f d := asOrdinal_eq _
theorem bvr_profile (h : ∀ d, PBVR f d < ⊤) : ↑(bProfile f h d) = PBVR f d := asOrdinal_eq _

theorem image_small {r : Ordinal.{u} → Rank.{u}} {v : Ordinal.{u} → Ordinal.{u}}
    (h : ∀ b, ↑(v b) = r b) : iSup r < ⊤ ↔ Small.{u} (Set.range v) := by
  rw [← Ordinal.bddAbove_iff_small]
  constructor
  · intro p
    refine ⟨asOrdinal p,?_⟩
    rintro _ ⟨i,rfl⟩
    exact WithTop.coe_le_coe.mp ((h i).le.trans ((le_iSup r i).trans_eq (asOrdinal_eq p).symm))
  · rintro ⟨b,hb⟩
    apply lt_of_le_of_lt _ (WithTop.coe_lt_top b)
    exact iSup_le fun i => (h i).ge.trans (WithTop.coe_le_coe.mpr (hb (Set.mem_range_self i)))

theorem vr_small : VR f < ⊤ ↔ Small.{u} (Set.range (vProfile f)) := image_small (vr_profile f)
theorem bvr_small (h : ∀ d, PBVR f d < ⊤) :
    BVR f < ⊤ ↔ Small.{u} (Set.range (bProfile f h)) := image_small (fun d => bvr_profile f d h)

/-- At each stage skip the earlier indices and every fiber below
the strict supremum of all earlier values. -/
def skips (v : Ordinal.{u} → Ordinal.{u}) (i : Ordinal.{u}) : Ordinal.{u} :=
  max (blsub i (fun j _ => skips v j))
    (blsub (blsub i (fun j _ => v (skips v j))) (fun b _ => sSup {k | v k = b}))
termination_by i
decreasing_by all_goals assumption

def Dichotomy (v : Ordinal.{u} → Ordinal.{u}) :=
  ∃ a : Ordinal.{u} → Ordinal.{u}, StrictMono a ∧
    ((∃ c, ∀ i, v (a i) = c) ∨ StrictMono (v ∘ a))

theorem dichotomy (v : Ordinal.{u} → Ordinal.{u}) : Dichotomy v := by
  by_cases h : ∀ b, BddAbove {i | v i = b}
  · refine ⟨skips v,?_,.inr ?_⟩
    · intro i j hij
      conv => rhs; rw [skips]
      exact (lt_blsub (fun i _ => skips v i) i hij).trans_le (le_max_left _ _)
    intro i j hij
    let B := blsub j (fun k _ => v (skips v k))
    have hB : v (skips v i) < B := lt_blsub (fun k _ => v (skips v k)) i hij
    change v (skips v i) < v (skips v j)
    apply hB.trans_le
    apply le_of_not_gt
    intro lt
    have l := lt_blsub (fun b _ => sSup {k | v k = b}) _ lt
    have e : blsub B (fun b _ => sSup {k | v k = b}) ≤ skips v j := by
      conv => rhs; rw [skips]
      exact le_max_right _ _
    exact (l.trans_le e).not_le (le_csSup (h _) rfl)
  push_neg at h
  obtain ⟨b,hb⟩ := h
  exact ⟨_,enumOrd_strictMono hb,.inl ⟨b,enumOrd_mem hb⟩⟩

theorem vr_dichotomy : Dichotomy (vProfile f) := dichotomy _
theorem bvr_dichotomy (h : ∀ d, PBVR f d < ⊤) : Dichotomy (bProfile f h) := dichotomy _

end Dissertation.Phase2.Signs.Ranks
