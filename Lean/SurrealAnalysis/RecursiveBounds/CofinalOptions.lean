import SurrealAnalysis.RecursiveBounds.Options

/-! B061, research proposal. The right options are an increasing sequence
of positive ordinal constants. Their surds are cofinal at the proposed
threshold, although the cut is constantly zero. -/

noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060

def tower (n : ℕ) : Ordinal.{u} := (phi omega0)^[n] (phi omega0 0)

theorem tower_step (n : ℕ) : tower (n+1) = phi omega0 (tower n) :=
  Function.iterate_succ_apply' _ _ _

theorem tower_strict : StrictMono (tower.{u}) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    rw [tower_step]
    exact (phi_normal omega0).strictMono (phi_pos omega0_pos 0)
  | succ n ih =>
    rw [tower_step (n+1),tower_step n]
    exact (phi_normal omega0).strictMono (by rwa [← tower_step])

theorem tower_below (n : ℕ) : tower n < phi (omega0.{u}+1) 0 := by
  have h := phi_fixed (Order.lt_succ omega0.{u}) 0
  induction n with
  | zero =>
    exact ((phi_normal omega0).strictMono (phi_pos (Ordinal.succ_pos omega0) 0)).trans_eq h
  | succ n ih =>
    rw [tower_step]
    exact ((phi_normal omega0).strictMono ih).trans_eq h

theorem tower_cofinal : (⨆ n : ℕ, tower.{u} n) = phi (omega0+1) 0 := by
  refine le_antisymm (Ordinal.iSup_le fun n => (tower_below n).le) ?_
  unfold tower
  rw [iSup_iterate_eq_nfp]
  let T := nfp (phi omega0.{u}) (phi omega0 0)
  have hf : ∀ b, ∀ _ : b < omega0+1, phi b T ≤ T := by
    intro b hb
    rw [Ordinal.add_one_eq_succ] at hb
    exact (phi_index_mono T (Order.lt_succ_iff.mp hb)).trans_eq
      ((phi_normal omega0).nfp_fp _)
  obtain ⟨c,hc⟩ := (le_iff_derivBFamily.{u,u} (o := omega0+1)
    (f := fun i _ => phi i) (fun i _ => phi_normal i)).mp hf
  have hc' : phi (omega0+1) c = T := by
    rw [phi_nonzero (a := omega0+1) (Ordinal.succ_pos omega0).ne']
    exact hc
  exact ((phi_normal _).monotone (Ordinal.zero_le c)).trans_eq hc'

def rightTerm (n : ℕ) (_ : Surreal.{u}) := toSurreal (tower.{u} n)

theorem right_surd (n : ℕ) (x : Surreal.{u}) : rho (rightTerm n x) = tower n := by
  have ht : omega0 ^ tower.{u} n = tower n := by
    cases n with
    | zero => simpa only [phi_zero] using phi_fixed omega0_pos (0 : Ordinal.{u})
    | succ n =>
      rw [tower_step]
      simpa only [phi_zero] using phi_fixed omega0_pos (tower.{u} n)
  rw [rho,rightTerm,length_ordinal,← ht,leading_power]

theorem right_rank (n : ℕ) : VR (rightTerm.{u} n) = ↑omega0 := by
  have h : Bound (rightTerm.{u} n) omega0 := by
    intro g x _
    rw [right_surd]
    exact (tower_below n).trans_le ((phi_normal _).monotone (Ordinal.zero_le _))
  apply vr_eq_of_bound_and_witness (gamma := 0) h
  apply rank_eq_of_least
  refine ⟨h 0,?_⟩
  intro b hb
  by_contra! l
  have test := hb 0 (by rw [length_zero]; exact phi_pos zero_lt_one 0)
  rw [right_surd] at test
  have bd : phi (b+1) 0 ≤ phi omega0 0 := phi_index_mono 0 (Order.succ_le_iff.mpr l)
  exact test.not_le (bd.trans (tower_strict.monotone (Nat.zero_le n)))

def zeroOptions : Options (fun i : ULift.{u} ℕ => rightTerm.{u} i.down) (fun _ => 0) where
  L _ := PEmpty
  R _ := ULift.{u} ℕ
  left _ e := nomatch e
  right x n := rightTerm n.down x
  evalL _ e := nomatch e
  evalR _ n := Value.apply n Value.input
  lt _ e := nomatch e
  gt x n := by
    change (0 : Surreal.{u}) < rightTerm n.down x
    rw [rightTerm,← Dissertation.B049.emb_zero]
    exact toSurreal.strictMono ((phi_pos omega0_pos 0).trans_le
      (tower_strict.monotone (Nat.zero_le n.down)))
  simple _ t _ _ := by rw [length_zero]; exact Ordinal.zero_le _

theorem cofinal_low_rank :
    (∀ n, VR (rightTerm.{u} n) = ↑omega0) ∧
    (length (0 : Surreal.{u}) < eps 0) ∧
    StrictMono (fun n : ℕ => rho ((zeroOptions.{u}).right 0 ⟨n⟩)) ∧
    (∀ n : ℕ, phi n 0 ≤ rho ((zeroOptions.{u}).right 0 ⟨n⟩)) ∧
    (⨆ n : ℕ, rho ((zeroOptions.{u}).right 0 ⟨n⟩)) = phi (omega0+1) 0 ∧
    VR (fun _ : Surreal.{u} => (0 : Surreal.{u})) = ↑(0 : Ordinal.{u}) := by
  simp only [zeroOptions,right_surd,length_zero]
  refine ⟨right_rank,phi_pos zero_lt_one 0,tower_strict,?_,tower_cofinal,?_⟩
  · intro n
    exact (phi_index_mono 0 (nat_lt_omega0 n).le).trans (tower_strict.monotone (Nat.zero_le n))
  · refine le_antisymm (vr_le_of_bound ?_) (by exact bot_le)
    intro g x _
    rw [rho_zero]
    exact phi_pos (Ordinal.succ_pos 0) g


/-- An exact successor criterion under a separately established upper bound.
The shorter-separator test refers to the values of both option families. -/
theorem separator_test {I : Type u} {G : I → Surreal.{u} → Surreal.{u}}
    {f : Surreal.{u} → Surreal.{u}} (o : Options G f) (a : Ordinal.{u})
    (upper : VR f ≤ ↑(a+1)) :
    VR f = ↑(a+1) ↔ ∃ g x, length x < eps g ∧
      ∀ z, (∀ i, o.left x i < z) → (∀ j, z < o.right x j) → phi (a+1) g ≤ length z := by
  have one : VR f = ↑(a+1) ↔ ¬ Bound f a := by
    rw [← vr_le_iff_bound, not_le]
    constructor
    · intro h
      rw [h, WithTop.coe_lt_coe]
      exact Order.lt_succ a
    · intro h
      refine le_antisymm upper ?_
      cases e : VR f with
      | top => exact le_top
      | coe b =>
        rw [e,WithTop.coe_lt_coe] at h
        exact WithTop.coe_le_coe.mpr (Order.succ_le_iff.mpr h)
  rw [one]
  constructor
  · intro h
    unfold Bound PartialBound at h
    push_neg at h
    obtain ⟨g,x,hx,l⟩ := h
    exact ⟨g,x,hx,fun z hl hr => l.trans ((rho_le_length _).trans (o.simple x z hl hr))⟩
  · rintro ⟨g,x,hx,h⟩ bound
    exact (h (f x) (o.lt x) (o.gt x)).not_lt
      (length_lt_of_rho_lt (height_fixed _ _) (bound g x hx))

end Dissertation.SurdReview
