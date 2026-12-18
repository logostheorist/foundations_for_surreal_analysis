import SurrealAnalysis.AtomicHeights.ExactHeights
import SurrealAnalysis.FirstWitness.FirstWitnessHeight

/-! Concrete witnesses, induced graphs and field language. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}
variable {k m : Surreal.{u} → Surreal.{u}} {T : Ordinal.{u}}

theorem omega_lt_eps (a : Ordinal.{u}) : omega0 < eps a := by
  have h := w_normal.strictMono (one_lt_phi zero_lt_one a)
  rw [opow_one,eps_omega_fixed] at h
  exact h

/-- Every strict sign predecessor of an ordinal is itself an ordinal. -/
theorem prior_ordinal {y : Surreal.{u}} {a : Ordinal.{u}} (hy : Prior y (ord a)) :
    y = ord (length y) := by
  have lt := (prior_shorter hy).trans_eq (length_ordinal a)
  have h := canonical_interval.mpr (show Extends y (ord a) from hy.1)
  have p := canonical_presents y
  apply unique_value p
  exact ⟨⟨fun z hz => (p.1.1 z hz).trans_le (le_length y),
    fun z hz => (toSurreal.strictMono lt).trans (h.2 z hz)⟩,
    fun z hz => (length_ordinal _).trans_le (p.2 z hz)⟩

/-- The zero and successor laws supply all finite inputs. -/
theorem finite_values (a : Analytic e l) (init : f 0 = ord omega0)
    (su : ∀ x, f (x+1) = e (f x)) (n : ℕ) :
    f (low n) = e^[n] (ord omega0) ∧ length (f (low n)) < eps 0 := by
  have eq : f (low n) = e^[n] (ord omega0) := by
    induction n with
    | zero => rw [low_zero,init]; rfl
    | succ n ih => rw [low_next,su,ih,Function.iterate_succ_apply']
  exact ⟨eq,eq.symm ▸ exp_iter a 0 n _ ((length_ordinal _).trans_lt (omega_lt_eps _))⟩

theorem lambda_omega (a : Analytic e l) (c : LCut e l f) (b : Bounds f)
    (init : f 0 = ord omega0) (su : ∀ x, f (x+1) = e (f x)) :
    f (ord omega0) = ord (eps 0) := by
  have upper : index f omega0 ≤ eps 0 := by
    apply b.upper
    intro y hy
    obtain ⟨n,hn⟩ := lt_omega0.mp ((prior_shorter hy).trans_eq (length_ordinal _))
    have eq : y = low n := (prior_ordinal hy).trans (congrArg (fun i => ord i) hn)
    rw [eq]
    exact (finite_values a init su n).2
  have lower := b.lower.epsilon 0
  rw [blockIndex,opow_zero,opow_one] at lower
  exact (l_ordinal c omega0).trans (congrArg (fun i => ord i) (upper.antisymm lower))

/-- A second check of BM Remark 5.22. The lambda finite orbit
is cofinal in epsilon zero by the block calculation. -/
theorem kappa_one (a : Analytic e l) (c : KCut e l k) (b : Bounds k)
    (init : k 0 = ord omega0) (bm : Bounds m)
    (mc : LCut e l m) (mi : m 0 = ord omega0) (su : ∀ x, m (x+1) = e (m x)) :
    k 1 = ord (eps 0) := by
  have upper : index k 1 ≤ eps 0 := by
    apply b.upper
    intro y hy
    have eq := lt_one_iff_zero.mp ((prior_shorter hy).trans_eq (length_ordinal _))
    rw [prior_ordinal hy,eq,Dissertation.B049.emb_zero,init,length_ordinal]
    exact omega_lt_eps _
  have prior : Prior (0 : Surreal.{u}) 1 := by
    refine ⟨canonical_interval.mp ⟨?_,?_⟩,zero_ne_one⟩ <;>
      intro y hy <;> exact ((prior_shorter hy.1).not_le
        (length_zero.trans_le (Ordinal.zero_le _))).elim
  obtain ⟨i,_,_,cof⟩ := bm.lower.block isLimit_omega0
  have lower : eps 0 ≤ index k 1 := by
    apply ((phi_normal 1).monotone (Ordinal.zero_le i)).trans
    apply cof
    intro j hj
    obtain ⟨n,rfl⟩ := lt_omega0.mp hj
    have lt : e^[n] (k 0) < k 1 :=
      (c 1).1.1 _ (Or.inr ⟨0,⟨prior,zero_lt_one⟩,n,rfl⟩)
    rw [init,← (finite_values a mi su n).1] at lt
    apply toSurreal.lt_iff_lt.mp
    rw [index,index,← l_ordinal mc,← k_ordinal c,emb_unit]
    exact lt
  rw [← emb_unit,k_ordinal c 1]
  exact congrArg (fun i => ord i) (upper.antisymm lower)

def FieldTree (e l : Surreal.{u} → Surreal.{u}) (T : Ordinal.{u}) :=
  length (1 : Surreal.{u}) < T ∧
  (∀ x y, length x < T → length y < T → length (x+y) < T) ∧
  (∀ x, length x < T → length (-x) < T) ∧ FieldBounds T ∧
  Preserves e T ∧ ∀ x, 0 < x → length x < T → length (l x) < T

theorem field_eps (a : Analytic e l) (i : Ordinal.{u}) : FieldTree e l (eps i) := by
  refine ⟨?_,fun x y hx hy => (length_add_le x y).trans_lt
    (nadd_lt_omega_fixed (eps_omega_fixed i) hx hy),?_,a.field i,a.exp i,a.log i⟩
  · rw [← emb_unit,length_ordinal]; exact one_lt_phi zero_lt_one i
  · intro x hx; rwa [length_neg]

theorem field_spectrum (a : Analytic e l) (b : Bounds f) :
    FieldTree e l T ∧ Preserves f T ↔ ∃ i, T = zeta i := by
  constructor
  · rintro ⟨h,c⟩
    rcases b.spectrum.mp c with rfl|⟨i,rfl|rfl⟩
    · exact (h.1.not_le (Ordinal.zero_le _)).elim
    · exact ⟨i,rfl⟩
    · have bad := h.2.1 (ord (zeta i)) 1 ((length_ordinal _).trans_lt (Order.lt_succ _)) h.1
      rw [← emb_succ,length_ordinal] at bad
      exact (lt_irrefl _ bad).elim
  · rintro ⟨i,rfl⟩
    have h := field_eps a (zeta i)
    rw [show eps (zeta i) = zeta i from phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i] at h
    exact ⟨h,zeta_closed b.upper i⟩

theorem first_family (a : Analytic e l) (bk : Bounds k) (bm : Bounds m) :
    IsLeast {t | FieldTree e l t ∧ Preserves k t ∧ Preserves m t} (zeta 0) := by
  refine ⟨⟨((field_spectrum a bk).mpr ⟨0,rfl⟩).1,bk.first.1.2,bm.first.1.2⟩,?_⟩
  intro t h
  obtain ⟨i,rfl⟩ := (field_spectrum a bk).mp ⟨h.1,h.2.1⟩
  exact (phi_normal 2).monotone (Ordinal.zero_le _)

def TotalGraph (f : Surreal.{u} → Surreal.{u}) (T : Ordinal.{u}) :=
  ∀ x ∈ tree T, ∃ y ∈ tree T, f x = y

theorem graph_iff : TotalGraph f T ↔ Preserves f T := by
  refine ⟨fun h x hx => ?_,fun h x hx => ⟨f x,h x hx,rfl⟩⟩
  obtain ⟨y,hy,eq⟩ := h x hx
  exact eq.symm ▸ hy

theorem graph_spectrum (a : Analytic e l) (bk : Bounds k) (bm : Bounds m) :
    FieldTree e l T ∧ TotalGraph k T ∧ TotalGraph m T ↔ ∃ i, T = zeta i := by
  rw [graph_iff,graph_iff]
  refine ⟨fun h => (field_spectrum a bk).mp ⟨h.1,h.2.1⟩,fun h => ?_⟩
  exact ⟨((field_spectrum a bk).mpr h).1,((field_spectrum a bk).mpr h).2,
    ((field_spectrum a bm).mpr h).2⟩

end Dissertation.LogAtomic
