import SurrealAnalysis.AtomicHeights.AtomicModels

/-! Index recovery, saturation and the least field height also witnessing
a specified trace. All equivalence predicates are ambient predicates. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}
open Dissertation.B047
variable {k m : Surreal.{u} → Surreal.{u}} {T : Ordinal.{u}}

theorem index_length (p : ∀ x y, Prior x y → Prior (f x) (f y)) (x : Surreal.{u}) :
    length x ≤ length (f x) := by
  have aux (a : Ordinal.{u}) : ∀ z, length z = a → length z ≤ length (f z) := by
    induction a using Ordinal.induction with
    | h a ih =>
      intro z eq
      have step (y) (h : Prior y z) : length y < length (f z) :=
        (ih _ ((prior_shorter h).trans_eq eq) y rfl).trans_lt (prior_shorter (p y z h))
      exact cut_bound (canonical_presents z) _ (fun y hy => step y hy.1) (fun y hy => step y hy.1)
  exact aux _ x rfl

theorem exact_image (p : ∀ x y, Prior x y → Prior (f x) (f y)) (h : Preserves f T) :
    f '' tree T = Set.range f ∩ tree T := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,h x hx⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,(index_length p x).trans_lt hx,rfl⟩

variable {C : Surreal.{u} → Set Surreal.{u}}
structure Representatives (f : Surreal.{u} → Surreal.{u}) (C : Surreal.{u} → Set Surreal.{u}) : Prop where
  prior : ∀ x y, Prior x y → Prior (f x) (f y)
  mem : ∀ a, f a ∈ C a
  simple : ∀ a y, y ∈ C a → Extends (f a) y

theorem Representatives.witness (r : Representatives f C) (a : Surreal.{u}) :
    (C a ∩ tree T).Nonempty ↔ length (f a) < T :=
  Dissertation.FirstWitnessHeight.representative length (C a)
    (isPrefix := Extends) (fun _ _ h => h.1) (r.mem a) (r.simple a) T

theorem Representatives.index_iff (r : Representatives f C) (h : Preserves f T)
    (a : Surreal.{u}) : (C a ∩ tree T).Nonempty ↔ a ∈ tree T := by
  rw [r.witness]
  exact ⟨fun lt => (index_length r.prior a).trans_lt lt,h a⟩

def saturation (C : Surreal.{u} → Set Surreal.{u}) (T : Ordinal.{u}) :=
  {y | ∃ a, y ∈ C a ∧ (C a ∩ tree T).Nonempty}

theorem Representatives.saturation_eq (r : Representatives f C) (h : Preserves f T) :
    saturation C T = ⋃ a ∈ tree T, C a := by
  ext y
  simp only [saturation,Set.mem_setOf_eq,Set.mem_iUnion,r.index_iff h]
  exact ⟨fun ⟨a,hy,ha⟩ => ⟨a,ha,hy⟩,fun ⟨a,ha,hy⟩ => ⟨a,hy,ha⟩⟩

/-- The common family includes the ordered field, exp and positive log.
Here the least admissible height above the birthday is computed exactly. -/
theorem Representatives.first_closed (r : Representatives f C) (a : Surreal.{u})
    (h : Analytic e l) (bk : Bounds k) (bm : Bounds m) :
    IsLeast {t | (C a ∩ tree t).Nonempty ∧ FieldTree e l t ∧ TotalGraph k t ∧ TotalGraph m t}
      (nfp eps (length (f a) + 1)) := by
  let t := nfp eps (length (f a) + 1)
  have fix : eps t = t := (phi_normal 1).nfp_fp _
  constructor
  · refine ⟨r.witness a |>.mpr ?_,(graph_spectrum h bk bm).mpr ?_⟩
    · exact Order.succ_le_iff.mp (le_nfp eps _)
    · obtain ⟨i,hi⟩ := zeta_range fix
      exact ⟨i,hi.symm⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := (graph_spectrum h bk bm).mp hu.2
    exact nfp_le_fp (phi_normal 1).monotone (Order.succ_le_iff.mpr ((r.witness a).mp hu.1))
      (phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i).le

def perturb (T : Ordinal.{u}) := ord omega0 + omegaMap (-(ord T))

theorem omitted (i : Ordinal.{u}) :
    ord omega0 < perturb (eps i) ∧ perturb (eps i) < ord omega0 + 1 ∧
      perturb (eps i) ∉ tree (eps i) := by
  have pos : 0 < ord (eps i) := by
    rw [← Dissertation.B049.emb_zero]
    exact toSurreal.strictMono (phi_pos zero_lt_one _)
  have lt := (Dissertation.ExpDiagram.increasing (neg_lt_zero.mpr pos)).trans_eq
    Dissertation.ExpDiagram.unit
  refine ⟨lt_add_of_pos_right _ (onto _).choose.pos,add_lt_add_left lt _,?_⟩
  intro hx
  have sm := sub_closed (eps_omega_fixed i) hx
    ((length_ordinal omega0).trans_lt (omega_lt_eps i))
  rw [perturb,add_sub_cancel_left] at sm
  have bad := (omega_lower _).trans_lt sm
  rw [length_neg,length_ordinal] at bad
  exact (lt_irrefl _ bad)

/-- The class indexed by zero contains the indicated interval. -/
theorem strict_trace (i : Ordinal.{u})
    (interval : ∀ x, ord omega0 ≤ x → x < ord omega0 + 1 → x ∈ C 0) :
    (C 0 ∩ tree (eps i)).Nonempty ∧ C 0 ∩ tree (eps i) ⊂ C 0 := by
  obtain ⟨lo,hi,bad⟩ := omitted i
  exact ⟨⟨_,interval _ le_rfl (lt_add_one _),(length_ordinal _).trans_lt (omega_lt_eps _)⟩,
    Set.inter_subset_left,fun h => bad (h (interval _ lo.le hi)).2⟩

end Dissertation.LogAtomic
