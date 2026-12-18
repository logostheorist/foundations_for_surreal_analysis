import SurrealAnalysis.Inverses.GeneticShift

/-! Exact action and birthdays of the two shifts. All ranks use the
actual B060 and B050 definitions, with the strict birthday cutoff. -/
noncomputable section
universe u
namespace Dissertation.Inverse
open Ordinal Dissertation.B060 Dissertation.SurdReview
open scoped Classical

theorem eps_limit (γ : Ordinal.{u}) : IsLimit (eps γ) := by
  rw [← eps_omega_fixed γ]
  exact isLimit_opow_left isLimit_omega0 (phi_pos zero_lt_one γ).ne'

theorem low_short (n : ℕ) (γ : Ordinal.{u}) : length (low n) < eps γ := by
  rw [low,length_ordinal]
  induction n with
  | zero => rw [Nat.cast_zero]; exact phi_pos zero_lt_one γ
  | succ n ih => rw [Nat.cast_succ]; exact (eps_limit γ).succ_lt ih

theorem high_length (n : ℕ) : length (high.{u} n) = eps 0 + n := length_ordinal _
theorem high_long (n : ℕ) : eps 0 ≤ length (high.{u} n) := by
  rw [high_length]
  exact Ordinal.le_add_right _ _

theorem high_short (n : ℕ) {γ : Ordinal.{u}} (p : 0 < γ) : length (high n) < eps γ := by
  rw [high_length]
  induction n with
  | zero => rw [Nat.cast_zero,add_zero]; exact (phi_normal 1).strictMono p
  | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact (eps_limit γ).succ_lt ih

theorem separated_chains (m n : ℕ) : low.{u} m ≠ high n :=
  fun e => ((low_short m 0).trans_le (high_long n)).ne (congrArg length e)

theorem low_inj : Function.Injective low.{u} :=
  fun _ _ e => Nat.cast_inj.mp (toSurreal.injective e)

theorem high_inj : Function.Injective high.{u} :=
  fun _ _ e => Nat.cast_inj.mp ((Ordinal.add_left_cancel _).mp (toSurreal.injective e))

theorem low_zero : low.{u} 0 = 0 := by rw [low,Nat.cast_zero,Dissertation.B049.emb_zero]
theorem low_next (n : ℕ) : low.{u} (n+1) = low n + 1 := by
  rw [low,low,Nat.cast_succ,Ordinal.add_one_eq_succ,emb_succ]
theorem high_next (n : ℕ) : high.{u} (n+1) = high n + 1 := by
  rw [high,high,Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ,emb_succ]

private theorem mark_on (a : ℕ → Surreal.{u}) (n : ℕ) : mark a (a n) = 1 :=
  if_pos ⟨⟨n⟩,rfl⟩

private theorem mark_off {a : ℕ → Surreal.{u}} {x : Surreal.{u}}
    (h : ∀ i, a i ≠ x) : mark a x = 0 :=
  if_neg fun ⟨i,e⟩ => h i.down e

private theorem point_on (x : Surreal.{u}) : point x x = 1 :=
  mark_on (fun _ => x) 0

private theorem point_off {x y : Surreal.{u}} (h : x ≠ y) : point x y = 0 :=
  mark_off (fun _ => h)

theorem forward_low (n : ℕ) : forward (low.{u} n) = low (n+1) := by
  rw [forward, mark_on,point_off (show E ≠ low.{u} n from (separated_chains n 0).symm),
    mark_off (a := next high) (fun i => (separated_chains n (i+1)).symm),low_next]
  simp
theorem backward_high (n : ℕ) : backward (high.{u} n) = high (n+1) := by
  rw [backward,mark_on,mark_off (a := next low) (fun i => separated_chains (i+1) n),
    point_off (show (0 : Surreal.{u}) ≠ high n by rw [← low_zero]; exact separated_chains 0 n),
    high_next]
  simp

theorem forward_E : forward E.{u} = 0 := by
  rw [forward,point_on,E,mark_off (a := low) (fun i => separated_chains i 0),
    mark_off (a := next high) (fun i e => (Nat.succ_ne_zero i) (high_inj e))]
  simp

theorem backward_zero : backward (0 : Surreal.{u}) = E := by
  rw [backward,point_on,← low_zero,
    mark_off (a := next low) (fun i e => (Nat.succ_ne_zero i) (low_inj e)),
    mark_off (a := high) (fun i => (separated_chains 0 i).symm)]
  simp [low_zero]

theorem forward_high (n : ℕ) : forward (high.{u} (n+1)) = high n := by
  have ne : E ≠ high.{u} (n+1) := fun e => Nat.succ_ne_zero n (high_inj e.symm)
  rw [forward,point_off ne,mark_off (a := low) (fun i => separated_chains i (n+1)),
    show mark (next high) (high.{u} (n+1)) = 1 from mark_on (next high) n,high_next]
  simp

theorem backward_low (n : ℕ) : backward (low.{u} (n+1)) = low n := by
  have ne : (0 : Surreal.{u}) ≠ low (n+1) := by
    rw [← low_zero]
    exact fun e => Nat.succ_ne_zero n (low_inj e.symm)
  rw [backward,point_off ne,mark_off (a := high) (fun i => (separated_chains (n+1) i).symm),
    show mark (next low) (low.{u} (n+1)) = 1 from mark_on (next low) n,low_next]
  simp

theorem outside {x : Surreal.{u}} (l : ∀ n, low n ≠ x) (h : ∀ n, high n ≠ x) :
    forward x = x ∧ backward x = x := by
  have z := l 0
  rw [low_zero] at z
  rw [forward,backward,mark_off l,mark_off h,point_off z,
    point_off (show E ≠ x from h 0),mark_off (a := next high) (fun i => h (i+1)),
    mark_off (a := next low) (fun i => l (i+1))]
  simp

theorem cases_shift (x : Surreal.{u}) :
    (∃ n, low n = x) ∨ (∃ n, high n = x) ∨ (forward x = x ∧ backward x = x) := by
  by_cases l : ∃ n, low n = x
  · exact Or.inl l
  by_cases h : ∃ n, high n = x
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (outside (not_exists.mp l) (not_exists.mp h)))

theorem inverse_identities (x : Surreal.{u}) :
    backward (forward x) = x ∧ forward (backward x) = x := by
  rcases cases_shift x with ⟨n,rfl⟩|⟨n,rfl⟩|⟨f,b⟩
  · rw [forward_low,backward_low]
    refine ⟨rfl,?_⟩
    cases n with
    | zero => rw [low_zero,backward_zero,forward_E]
    | succ n => rw [backward_low,forward_low]
  · rw [backward_high,forward_high]
    refine ⟨?_,rfl⟩
    cases n with
    | zero => change backward (forward E) = E; rw [forward_E,backward_zero]
    | succ n => rw [forward_high,backward_high]
  · rw [f,b,f]; exact ⟨rfl,rfl⟩


theorem length_E : length E.{u} = eps 0 := by rw [E,high_length,Nat.cast_zero,add_zero]

theorem high_step (n : ℕ) : length (high.{u} (n+1)) = length (high n) + 1 := by
  rw [high_length,high_length,Nat.cast_succ,add_assoc]

theorem low_step (n : ℕ) : length (low.{u} (n+1)) = length (low n) + 1 := by
  rw [low,low,length_ordinal,length_ordinal,Nat.cast_succ]

theorem forward_preserves {T : Ordinal.{u}} (lim : IsLimit T) : Preserves forward T := by
  intro x hx
  rcases cases_shift x with ⟨n,rfl⟩|⟨n,rfl⟩|⟨f,_⟩
  · rw [forward_low,low_step]
    exact lim.succ_lt hx
  · cases n with
    | zero =>
      change length (forward E) < _
      rw [forward_E,length_zero]
      exact (Ordinal.zero_le _).trans_lt hx
    | succ n =>
      rw [forward_high]
      rw [high_step] at hx
      exact (Order.lt_succ _).trans hx
  · rwa [f]

theorem backward_except {T : Ordinal.{u}} (lim : IsLimit T)
    {x : Surreal.{u}} (hx : length x < T) (nz : x ≠ 0) : length (backward x) < T := by
  rcases cases_shift x with ⟨n,rfl⟩|⟨n,rfl⟩|⟨_,b⟩
  · cases n with
    | zero => exact (nz low_zero).elim
    | succ n =>
      rw [backward_low]
      rw [low_step] at hx
      exact (Order.lt_succ _).trans hx
  · rw [backward_high,high_step]
    exact lim.succ_lt hx
  · rwa [b]

theorem backward_preserves {T : Ordinal.{u}} (lim : IsLimit T) (lt : eps 0 < T) :
    Preserves backward T := by
  intro x hx
  by_cases eq : x = 0
  · rwa [eq,backward_zero,length_E]
  exact backward_except lim hx eq

theorem zero_fibre (x : Surreal.{u}) : forward x = 0 ↔ x = E := by
  refine ⟨fun h => ?_,fun h => h ▸ forward_E⟩
  exact (inverse_identities x).1.symm.trans ((congrArg backward h).trans backward_zero)

theorem first_image : forward '' tree (eps.{u} 0) = tree (eps 0) \ {0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨forward_preserves (eps_limit 0) x hx,?_⟩
    intro hz
    have eq := (zero_fibre x).mp hz
    exact (show length x < eps 0 from hx).ne ((congrArg length eq).trans length_E)
  · rintro ⟨hy,nz⟩
    exact ⟨backward y,backward_except (eps_limit 0) hy nz,(inverse_identities y).2⟩

theorem missed_witness :
    (¬ ∃ x ∈ tree (eps.{u} 0), forward x = 0) ∧
    (∃! x, x ∈ tree (eps.{u} 1) ∧ forward x = 0) ∧
    (∀ x : Surreal.{u}, forward x = 0 → length x = eps 0) := by
  simp only [zero_fibre,exists_eq_right]
  refine ⟨fun h => (show length E.{u} < eps 0 from h).ne length_E,?_,?_⟩
  · exact ⟨E,⟨length_E.trans_lt eps_zero_lt_eps_one,rfl⟩,fun _ h => h.2⟩
  · rintro _ rfl
    exact length_E

theorem forward_ranks : VR forward.{u} = 0 ∧ BVR forward.{u} = 0 := by
  have h := fun γ : Ordinal.{u} => forward_preserves (eps_limit γ)
  exact ⟨(zero_vr _).mpr h,(zero_bvr _).mpr h⟩

theorem later_partial {γ : Ordinal.{u}} (p : 0 < γ) :
    PVR backward γ = 0 ∧ backward '' tree (eps γ) = tree (eps γ) := by
  have h := backward_preserves (eps_limit γ) ((phi_normal 1).strictMono p)
  refine ⟨rank_eq_of_least (least_zero ((partial_zero_iff _ _).mpr
    (fun x hx => (rho_le_length _).trans_lt (h x hx)))),?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h x hx
  · intro hy
    exact ⟨forward y,forward_preserves (eps_limit γ) y hy,(inverse_identities y).1⟩

theorem level_one (γ : Ordinal.{u}) : Preserves backward (zeta γ) := by
  have lim : IsLimit (zeta γ) := by
    have eq : omega0 ^ zeta γ = zeta γ := by
      simpa only [phi_zero] using phi_fixed (a := 2) (b := 0) (by norm_num) γ
    rw [← eq]
    exact isLimit_opow_left isLimit_omega0 (phi_pos (by norm_num : (0 : Ordinal.{u}) < 2) γ).ne'
  exact backward_preserves lim ((eps_zero_lt_eps_one.trans eps_one_lt_H).trans_le
    ((phi_normal 2).monotone (Ordinal.zero_le γ)))

theorem first_partial : PVR backward.{u} 0 = 1 := by
  apply rank_eq_of_least (least_one ?_ ?_)
  · apply (partial_one_iff _ _).mpr
    intro x hx
    exact (rho_le_length _).trans_lt (level_one 0 x
      (hx.trans (eps_zero_lt_eps_one.trans eps_one_lt_H)))
  · intro h
    have l := length_lt_of_rho_lt (eps_omega_fixed 0)
      ((partial_zero_iff _ _).mp h 0 (by rw [length_zero]; exact phi_pos zero_lt_one _))
    rw [backward_zero,length_E] at l
    exact lt_irrefl _ l

theorem backward_ranks : VR backward.{u} = 1 ∧ BVR backward.{u} = 1 := by
  have lo : 1 ≤ VR backward.{u} := first_partial.symm.trans_le
    (le_iSup (fun γ => PVR backward.{u} γ) 0)
  have hi : BVR backward.{u} ≤ 1 := by
    apply (uniform_iff _ 1).mpr
    norm_num
    exact level_one
  exact ⟨((bridge _).1.trans hi).antisymm lo,hi.antisymm (lo.trans (bridge _).1)⟩

end Dissertation.Inverse
