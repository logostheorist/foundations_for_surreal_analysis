import SurrealAnalysis.Majorants.B049

noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060 Dissertation.B049

def majorant (x : Surreal.{u}) := toSurreal (alpha x)
def deficit (x : Surreal.{u}) := majorant x - x

theorem sub_closed {T : Ordinal.{u}} (ht : omega0 ^ T = T)
    {x y : Surreal.{u}} (hx : length x < T) (hy : length y < T) :
    length (x-y) < T := by
  rw [sub_eq_add_neg]
  exact (length_add_le _ _).trans_lt
    (nadd_lt_omega_fixed ht hx (by rwa [length_neg]))

theorem split_length {T : Ordinal.{u}} (ht : omega0 ^ T = T) (x : Surreal.{u}) :
    length x < T ↔ length (majorant x) < T ∧ length (deficit x) < T := by
  constructor
  · intro hx
    have h : length (majorant x) < T := by
      rw [majorant,length_ordinal]
      exact (least (le_length x)).trans_lt hx
    exact ⟨h,sub_closed ht h hx⟩
  · rintro ⟨h,k⟩
    simpa only [deficit,sub_sub_cancel] using sub_closed ht h k

theorem split_test (f : Surreal.{u} → Surreal.{u}) (U T : Ordinal.{u})
    (ht : omega0 ^ T = T) :
    (∀ x, length x < U → rho (f x) < T) ↔
    (∀ x, length x < U → rho (majorant (f x)) < T) ∧
    (∀ x, length x < U → rho (deficit (f x)) < T) := by
  have eq (z : Surreal.{u}) : rho z < T ↔ length z < T :=
    ⟨length_lt_of_rho_lt ht,fun h => (rho_le_length z).trans_lt h⟩
  simp only [eq]
  constructor
  · intro h
    exact ⟨fun x hx => ((split_length ht _).mp (h x hx)).1,
      fun x hx => ((split_length ht _).mp (h x hx)).2⟩
  · exact fun h x hx => (split_length ht _).mpr ⟨h.1 x hx,h.2 x hx⟩

theorem height_fixed (a g : Ordinal.{u}) :
    omega0 ^ phi (a + 1) g = phi (a + 1) g := by
  simpa only [phi_zero] using phi_fixed (b := 0) (a := a+1) (Ordinal.succ_pos a) g

theorem split_vr (f : Surreal.{u} → Surreal.{u}) :
    VR f = max (VR (majorant ∘ f)) (VR (deficit ∘ f)) := by
  have cut (a : Ordinal.{u}) : VR f ≤ ↑a ↔
      max (VR (majorant ∘ f)) (VR (deficit ∘ f)) ≤ ↑a := by
    rw [max_le_iff,vr_le_iff_bound,vr_le_iff_bound,vr_le_iff_bound]
    constructor
    · intro h
      exact ⟨fun g => ((split_test f (eps g) _ (height_fixed a g)).mp (h g)).1,
        fun g => ((split_test f (eps g) _ (height_fixed a g)).mp (h g)).2⟩
    · exact fun h g => (split_test f (eps g) _ (height_fixed a g)).mpr ⟨h.1 g,h.2 g⟩
  apply le_antisymm
  · cases h : max (VR (majorant ∘ f)) (VR (deficit ∘ f)) with
    | top => exact le_top
    | coe a => exact (cut a).mpr h.le
  · cases h : VR f with
    | top => exact le_top
    | coe a => exact (cut a).mp h.le

/-- Pointwise preservation split for the BVR tests. -/
theorem split_preserves (f : Surreal.{u} → Surreal.{u}) (a g : Ordinal.{u}) :
    Preserves f (phi (a+1) g) ↔
    Preserves (majorant ∘ f) (phi (a+1) g) ∧ Preserves (deficit ∘ f) (phi (a+1) g) := by
  constructor
  · intro h
    exact ⟨fun x hx => ((split_length (height_fixed a g) _).mp (h x hx)).1,
      fun x hx => ((split_length (height_fixed a g) _).mp (h x hx)).2⟩
  · exact fun h x hx => (split_length (height_fixed a g) _).mpr ⟨h.1 x hx,h.2 x hx⟩

/-- Abstract cut induction. O x collects the evaluated options on both sides.
The cut birthday bound and closure of the option language are explicit premises. -/
theorem cut_step (f : Surreal.{u} → Surreal.{u}) (O : Surreal.{u} → Set Surreal.{u})
    (m : Ordinal.{u})
    (birth : ∀ x T, (∀ z ∈ O x, length z < T) → length (f x) ≤ T)
    (closed : ∀ x g, length x < phi (m+1) g →
      (∀ y, length y < length x → length (f y) < phi (m+1) g) →
      ∀ z ∈ O x, length z < phi (m+1) g) :
    ∀ g, Preserves f (phi ((m+1)+1) g) := by
  have stage (i : Ordinal.{u}) : ∀ x, length x = i → length (f x) ≤ phi (m+1) (Order.succ i) := by
    induction i using Ordinal.induction with
    | h i ih =>
      intro x hx
      apply birth
      apply closed
      · rw [hx]
        exact (Order.lt_succ i).trans_le (phi_normal _).le_apply
      · intro y hy
        rw [hx] at hy
        exact (ih _ hy y rfl).trans_lt ((phi_normal _).strictMono (Order.succ_lt_succ hy))
  intro g x hx
  let T := phi ((m+1)+1) g
  have ht : IsLimit T := by
    have h : omega0 ^ T = T := height_fixed _ _
    have hp : 0 < T := by rw [← h]; exact opow_pos _ omega0_pos
    rw [← h]
    exact isLimit_opow_left isLimit_omega0 hp.ne'
  exact (stage _ x rfl).trans_lt (((phi_normal (m+1)).strictMono
    (ht.succ_lt hx)).trans_eq (phi_fixed (Order.lt_succ (m+1)) g))


open SetTheory

/-- The options are small families. Their lengths may be cofinal in T. -/
theorem birth_of_simplest {I J : Type u} (l : I → Surreal.{u}) (r : J → Surreal.{u})
    (z : Surreal.{u}) (sep : ∀ i j, l i < r j)
    (simple : ∀ t, (∀ i, l i < t) → (∀ j, t < r j) → length z ≤ length t)
    (T : Ordinal.{u}) (hl : ∀ i, length (l i) < T) (hr : ∀ j, length (r j) < T) :
    length z ≤ T := by
  choose a ha ea using fun i => length_eq_numericBirthday (l i)
  choose b hb eb using fun j => length_eq_numericBirthday (r j)
  let p : PGame.{u} := ⟨I,J,fun i => (a i).val,fun j => (b j).val⟩
  have hp : p.Numeric := by
    refine PGame.Numeric.mk (x := p) (fun i j => ?_) (fun i => (a i).property)
      (fun j => (b j).property)
    have h := sep i j
    rw [← ha,← hb] at h
    exact h
  let t := Surreal.mk p hp
  have s : length z ≤ length t := by
    apply simple
    · intro i
      rw [← ha]
      exact Surreal.mk_moveLeft_lt_mk hp i
    · intro j
      rw [← hb]
      exact Surreal.mk_lt_mk_moveRight hp j
  refine s.trans ((csInf_le' (s := numericBirthdays t) ⟨⟨p,hp⟩,rfl,rfl⟩).trans ?_)
  apply le_of_not_gt
  intro h
  rcases PGame.lt_birthday_iff.mp h with ⟨i,hi⟩|⟨j,hj⟩
  · exact (hl i).not_le (hi.trans_eq (ea i))
  · exact (hr j).not_le (hj.trans_eq (eb j))


theorem leading_power (d : Ordinal.{u}) : leading (omega0 ^ d) = omega0 ^ d := by
  rw [leading,if_neg (ne_of_gt (opow_pos _ omega0_pos)),log_opow one_lt_omega0]

theorem below_power {x : Surreal.{u}} {d : Ordinal.{u}} :
    rho x < omega0 ^ d ↔ length x < omega0 ^ d := by
  refine ⟨fun h => lt_of_not_ge fun l => ?_, fun h => (rho_le_length _).trans_lt h⟩
  exact h.not_le ((leading_power d).symm.trans_le (leading_mono l))

/-- The only omega-map hypothesis is the upper birthday estimate of
van den Dries and Ehrlich, Lemma 4.1. -/
theorem omega_step (w : Surreal.{u} → Surreal.{u})
    (upper : ∀ x, length (w x) ≤ omega0 ^ length x)
    {b c : Surreal.{u}} {d : Ordinal.{u}}
    (hb : rho b < omega0 ^ d) (hc : rho c < omega0 ^ d) :
    rho (w (b+c)) < omega0 ^ (omega0 ^ d) := by
  apply below_power.mpr
  apply (upper _).trans_lt
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (length_add_le _ _).trans_lt
  exact B045.principal_natural d (below_power.mp hb) (below_power.mp hc)

theorem rho_add (x y : Surreal.{u}) : rho (x+y) ≤ max (rho x) (rho y) := by
  by_contra! l
  by_cases e : length (x+y) = 0
  · simp only [rho,leading,if_pos e] at l
    exact l.not_le (Ordinal.zero_le _)
  let d := log omega0 (length (x+y))
  have eq : rho (x+y) = omega0 ^ d := if_neg e
  rw [eq,max_lt_iff] at l
  have lt := (length_add_le x y).trans_lt
    (B045.principal_natural d (below_power.mp l.1) (below_power.mp l.2))
  exact (below_power.mpr lt).ne eq

theorem rho_split (x : Surreal.{u}) :
    rho x = max (rho (majorant x)) (rho (deficit x)) := by
  have h : rho (majorant x) ≤ rho x := by
    apply leading_mono
    rw [majorant,length_ordinal]
    exact least (le_length x)
  apply le_antisymm
  · have l := rho_add (majorant x) (-deficit x)
    rwa [rho_neg,← sub_eq_add_neg,show majorant x - deficit x = x from sub_sub_cancel _ _] at l
  · refine max_le h ?_
    unfold deficit
    rw [sub_eq_add_neg]
    exact (rho_add _ _).trans (max_le h (rho_neg _).le)

#print axioms rho_split
#print axioms split_vr
#print axioms split_preserves
#print axioms cut_step
#print axioms birth_of_simplest
#print axioms omega_step
end Dissertation.SurdReview
