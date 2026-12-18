import SurrealAnalysis.Ordinals.Selectors

/-! Addendum 14, natural grids. The index family depends on the entire
prescribed function p. No computability premise is made. -/
noncomputable section
namespace Dissertation.Phase2.Compounds.Grid
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 Dissertation.Selectors Ordinal
open scoped Classical
universe u
variable {k : ℕ}

abbrev Lattice (k : ℕ) := Fin k → ℕ

def point (n : Lattice k) : Inputs.{u} k := fun i => n i

theorem point_injective : Function.Injective (point.{u} (k := k)) :=
  fun _ _ h => funext fun i => Nat.cast_injective (congrFun h i)

def table (p : Lattice k → ℕ) (x : Inputs.{u} k) : ℕ :=
  if h : ∃ n, point n = x then p h.choose else 0

def extension (p : Lattice k → ℕ) : Op.{u} k := fun x => (table p x : Surreal)

theorem at_point (p : Lattice k → ℕ) (n : Lattice k) : table p (point.{u} n) = p n := by
  have h : ∃ m, point.{u} m = point n := ⟨n,rfl⟩
  rw [table,dif_pos h,point_injective h.choose_spec]

theorem on_grid (p : Lattice k → ℕ) (n : Lattice k) :
    extension p (point.{u} n) = (p n : Surreal.{u}) := by rw [extension,at_point]

theorem off_grid (p : Lattice k → ℕ) (x : Inputs.{u} k) (h : ¬ ∃ n, point n = x) :
    extension p x = 0 := by rw [extension,table,dif_neg h,Nat.cast_zero]

theorem step_test (x y : Surreal.{u}) :
    step (x-y) * step (y-x) = if y = x then 1 else 0 := by
  rcases lt_trichotomy x y with h|rfl|h
  · simp [step,sub_neg.mpr h,h.ne']
  · simp [step]
  · simp [step,sub_neg.mpr h,h.ne]

def weight (n : Lattice k) (x : Inputs.{u} k) : List (Fin k) → Surreal.{u}
  | [] => 1
  | i :: t => (step (x i - n i) * step (n i - x i)) * weight n x t

theorem weight_eq (n : Lattice k) (x : Inputs.{u} k) (t : List (Fin k)) :
    weight n x t = if ∀ i ∈ t, point n i = x i then 1 else 0 := by
  induction t with
  | nil => simp [weight]
  | cons i t ih =>
    rw [weight,step_test,ih]
    by_cases h : point n i = x i
    · simp [show (n i : Surreal.{u}) = x i from h,h]
    · simp [show (n i : Surreal.{u}) ≠ x i from h,h]

def indicator (n : Lattice k) (x : Inputs.{u} k) := weight n x (List.finRange k)

theorem indicator_eq (n : Lattice k) (x : Inputs.{u} k) :
    indicator n x = if point n = x then 1 else 0 := by
  rw [indicator,weight_eq]
  simp [funext_iff]

abbrev Index (p : Lattice k → ℕ) := Σ n, Fin (p n)

def option (p : Lattice k → ℕ) (a : Index p) (x : Inputs.{u} k) : Surreal.{u} :=
  ((a.2.val : Surreal) + 1) * indicator a.1 x - 1

theorem option_eq (p : Lattice k → ℕ) (a : Index p) (x : Inputs.{u} k) :
    option p a x = if point a.1 = x then (a.2.val : Surreal.{u}) else -1 := by
  rw [option,indicator_eq]
  split <;> simp

def sides (p : Lattice k → ℕ) (x : Inputs.{u} k) : Sides.{u} :=
  ⟨Set.range (fun a => option p a x),∅⟩

theorem option_lt (p : Lattice k → ℕ) (a : Index p) (x : Inputs.{u} k) :
    option p a x < extension p x := by
  rw [option_eq]
  split
  next h =>
    rw [← h,on_grid]
    exact Nat.cast_lt.mpr a.2.isLt
  next =>
    exact (neg_lt_zero.mpr (one_pos : (0 : Surreal.{u}) < 1)).trans_le (Nat.cast_nonneg (table p x))

theorem prior_option (p : Lattice k → ℕ) (x : Inputs.{u} k) (j : ℕ) (hj : j < table p x) :
    (j : Surreal.{u}) ∈ (sides p x).L := by
  unfold table at hj
  split at hj
  next h =>
    refine ⟨⟨h.choose,j,hj⟩, ?_⟩
    change option p ⟨h.choose,j,hj⟩ x = _
    rw [option_eq,if_pos h.choose_spec]
  next => exact (Nat.not_lt_zero _ hj).elim

theorem nat_embedding (n : ℕ) : toSurreal (n : Ordinal.{u}) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    exact (emb_succ _).trans (congrArg (· + 1) ih)

theorem evaluates (p : Lattice k → ℕ) (x : Inputs.{u} k) :
    Presents (sides p x) (extension p x) := by
  refine ⟨⟨?_,fun _ e => False.elim e⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact option_lt _ _ _
  intro y h
  rw [extension,← nat_embedding,length_ordinal]
  cases ht : table p x with
  | zero => simp
  | succ j =>
    have l := h.1 _ (prior_option p x j (ht.symm ▸ Nat.lt_succ_self j))
    rw [← nat_embedding] at l
    rw [Nat.cast_succ]
    exact Order.succ_le_iff.mpr (toSurreal.lt_iff_lt.mp (l.trans_le (le_length y)))

theorem epsilon_output (p : Lattice k → ℕ) (x : Inputs.{u} k) (γ : Ordinal.{u}) :
    length (extension p x) < eps γ := by
  rw [extension,← nat_embedding,length_ordinal]
  apply (nat_lt_omega0 _).trans
  have h : 1 < eps γ := one_lt_phi zero_lt_one γ
  simpa only [opow_one,eps_omega_fixed] using (isNormal_opow one_lt_omega0).strictMono h

end Dissertation.Phase2.Compounds.Grid
