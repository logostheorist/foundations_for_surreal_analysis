import SurrealAnalysis.Atomic.OrdinalGrowth

/-! The scale formula and successor laws below are the external
inputs to the lower bound. We do not assume any rank or invariant
height for either map. All heights are ordinal, including successors. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}
variable {g : Ordinal.{u} → Ordinal.{u}} {T : Ordinal.{u}}

/-- Gonshor 10.11 and 10.14 restricted to positive ordinal exponents. -/
structure ExpScale (e : Surreal.{u} → Surreal.{u}) (g : Ordinal.{u} → Ordinal.{u}) : Prop where
  mono : StrictMono e
  formula : ∀ r, 0 < r → e (ord (omega0 ^ r)) = ord (omega0 ^ (omega0 ^ g r))
  ge : ∀ r, 0 < r → r ≤ g r
  fixed : ∀ r, 0 < r → omega0 ^ r = r → g r = Order.succ r

def index (f : Surreal.{u} → Surreal.{u}) (i : Ordinal.{u}) := length (f (ord i))

theorem growth (sc : ExpScale e g) (o : OnOrd f) (inc : StrictMono f)
    (init : f 0 = ord omega0) (su : ∀ a, e (f (ord a)) ≤ f (ord (Order.succ a))) :
    Growth (index f) := by
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    apply toSurreal.lt_iff_lt.mp
    change ord (length (f (ord a))) < ord (length (f (ord b)))
    rw [← o a,← o b]
    exact inc (toSurreal.strictMono ab)
  · rw [index,Dissertation.B049.emb_zero,init,length_ordinal]
  · intro a r rp le
    have base : ord (omega0 ^ r) ≤ f (ord a) := (toSurreal.monotone le).trans_eq (o a).symm
    have l := ((sc.mono.monotone base).trans (su a)).trans (le_length _)
    rw [sc.formula r rp] at l
    have bound : omega0 ^ (omega0 ^ g r) ≤ index f (Order.succ a) := toSurreal.le_iff_le.mp l
    have ge := w_normal.monotone (sc.ge r rp)
    have gt : r < omega0 ^ g r := by
      rcases (w_normal.le_apply (a := r)).eq_or_lt with eq|lt
      · rw [sc.fixed r rp eq.symm]
        exact eq.trans_lt (w_normal.strictMono (Order.lt_succ _))
      · exact lt.trans_le ge
    exact ⟨(w_normal.monotone (Order.succ_le_of_lt gt)).trans bound,
           (w_normal.monotone ge).trans bound⟩

structure Bounds (f : Surreal.{u} → Surreal.{u}) : Prop where
  upper : Budget f
  lower : Growth (index f)

/-- For kappa use strict exp-log separation, in particular one exponential. -/
theorem k_bounds (a : Analytic e l) (p : InfiniteLogs f l) (c : KCut e l f)
    (sc : ExpScale e g) (inc : StrictMono f) (init : f 0 = ord omega0)
    (sep : ∀ x y, x < y → e (f x) < f y) : Bounds f :=
  ⟨k_budget a p c,growth sc (k_ordinal c) inc init
    (fun i => (sep _ _ (toSurreal.strictMono (Order.lt_succ i))).le)⟩

/-- For lambda use Aschenbrenner–van den Dries–van der Hoeven 2.5. -/
theorem l_bounds (a : Analytic e l) (p : InfiniteLogs f l) (c : LCut e l f)
    (sc : ExpScale e g) (inc : StrictMono f) (init : f 0 = ord omega0)
    (su : ∀ x, f (x+1) = e (f x)) : Bounds f :=
  ⟨l_budget a p c,growth sc (l_ordinal c) inc init
    (fun i => by rw [emb_succ,su])⟩

theorem Bounds.invariant (b : Bounds f) :
    Preserves f T ↔ ∀ a < T, eps a < T :=
  ⟨fun c => b.lower.forces (fun i hi => c _ ((length_ordinal i).trans_lt hi)),
   fun c x hx => (pointwise b.upper x).trans_lt (c _ hx)⟩

theorem Bounds.ordinal_test (b : Bounds f) :
    Preserves f T ↔ ∀ a < T, index f a < T :=
  ⟨fun c i hi => c _ ((length_ordinal i).trans_lt hi),
    fun c => b.invariant.mpr (b.lower.forces c)⟩

theorem Bounds.first (b : Bounds f) :
    IsLeast {t | 0 < t ∧ Preserves f t} (zeta 0) :=
  ⟨⟨phi_pos (by norm_num) _,zeta_closed b.upper _⟩,fun _ h => least_zeta h.1 (b.invariant.mp h.2)⟩

theorem first_pair {k m : Surreal.{u} → Surreal.{u}} (a : Bounds k) (b : Bounds m) :
    IsLeast {t | 0 < t ∧ Preserves k t ∧ Preserves m t} (zeta 0) :=
  ⟨⟨a.first.1.1,a.first.1.2,b.first.1.2⟩,fun _ h => a.first.2 ⟨h.1,h.2.1⟩⟩

theorem fixed_of_limit (lt : IsLimit T) (c : ∀ a < T, eps a < T) : eps T = T :=
  le_antisymm (((phi_normal 1).limit_le lt).mpr fun a ha => (c a ha).le)
    (phi_normal 1).le_apply

theorem Bounds.spectrum (b : Bounds f) :
    Preserves f T ↔ T = 0 ∨ ∃ i, T = zeta i ∨ T = Order.succ (zeta i) := by
  rw [b.invariant]
  constructor
  · intro c
    induction T using Ordinal.limitRecOn with
    | H₁ => exact Or.inl rfl
    | H₂ a _ =>
      obtain ⟨i,hi⟩ := zeta_range (le_antisymm (Order.lt_succ_iff.mp (c a (Order.lt_succ a)))
        (phi_normal 1).le_apply)
      exact Or.inr ⟨i,Or.inr (congrArg Order.succ hi.symm)⟩
    | H₃ a ha _ =>
      obtain ⟨i,hi⟩ := zeta_range (fixed_of_limit ha c)
      exact Or.inr ⟨i,Or.inl hi.symm⟩
  · rintro (rfl|⟨i,rfl|rfl⟩) a ha
    · exact (ha.not_le (Ordinal.zero_le _)).elim
    · exact ((phi_normal 1).strictMono ha).trans_eq (phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i)
    · exact Order.lt_succ_iff.mpr (((phi_normal 1).monotone (Order.lt_succ_iff.mp ha)).trans_eq
        (phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i))

theorem Bounds.epsilon_test (b : Bounds f) (i : Ordinal.{u}) :
    Preserves f (eps i) ↔ eps i = i := by
  constructor
  · intro c
    exact (phi_normal 1).strictMono.injective (fixed_of_limit (eps_limit i) (b.invariant.mp c))
  · intro hi
    apply b.invariant.mpr
    rw [hi]
    exact fun a ha => ((phi_normal 1).strictMono ha).trans_eq hi

theorem Bounds.partial_rank (b : Bounds f) (i : Ordinal.{u}) :
    (eps i = i → PVR f i = 0) ∧ (eps i ≠ i → PVR f i = 1) := by
  have test : PartialBound f i 0 ↔ Preserves f (eps i) := by
    rw [partial_zero_iff]
    exact ⟨fun c x hx => length_lt_of_rho_lt (eps_omega_fixed _) (c _ hx),
      fun c x hx => (rho_le_length _).trans_lt (c _ hx)⟩
  refine ⟨fun hi => rank_eq_of_least (least_zero (test.mpr ((b.epsilon_test i).mpr hi))),
    fun hi => rank_eq_of_least (least_one ?_ (fun c => hi ((b.epsilon_test i).mp (test.mp c))))⟩
  apply (partial_one_iff _ _).mpr
  intro x hx
  exact (rho_le_length _).trans_lt (zeta_closed b.upper i x (hx.trans_le
    (phi_index_mono i (by norm_num : (1 : Ordinal.{u}) ≤ 2))))

theorem Bounds.ranks (b : Bounds f) : VR f = 1 ∧ BVR f = 1 := by
  have up : BVR f ≤ 1 := by
    apply (uniform_iff f 1).mpr
    rw [show (1 : Ordinal.{u})+1 = 2 by norm_num]
    exact zeta_closed b.upper
  have lo : 1 ≤ VR f := by
    rw [← (b.partial_rank 0).2 (phi_pos zero_lt_one _).ne']
    exact le_iSup (PVR f) 0
  exact ⟨((bridge f).1.trans up).antisymm lo,up.antisymm (lo.trans (bridge f).1)⟩

theorem Bounds.partial_bvr (b : Bounds f) (i : Ordinal.{u}) :
    PBVR f i = PVR f i := by
  have up : PBVR f i ≤ 1 := (le_iSup (PBVR f) i).trans b.ranks.2.le
  refine le_antisymm ?_ (partial_bridge f i)
  by_cases fixed : eps i = i
  · rw [(b.partial_rank i).1 fixed]
    apply (tail_iff f i 0).mpr
    intro j _
    rcases (Ordinal.zero_le j).eq_or_lt with eq|pos
    · rw [← eq,zero_add]; exact (b.epsilon_test i).mpr fixed
    · exact (tail_iff f i 1).mp up j (Order.one_le_iff_pos.mpr pos)
  · rw [(b.partial_rank i).2 fixed]; exact up

theorem Bounds.fixed_value (b : Bounds f) (o : OnOrd f) (i : Ordinal.{u}) :
    f (ord (zeta i)) = ord (zeta i) := by
  have eq : eps (zeta i) = zeta i := phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i
  have upper : index f (zeta i) ≤ zeta i :=
    (pointwise b.upper _).trans_eq ((congrArg eps (length_ordinal _)).trans eq)
  have lo : zeta i ≤ index f (zeta i) := w_normal.le_apply.trans (b.lower.pow _)
  exact (o _).trans (congrArg (fun a => ord a) (upper.antisymm lo))

end Dissertation.LogAtomic
