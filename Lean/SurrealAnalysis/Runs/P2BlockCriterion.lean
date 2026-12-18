import SurrealAnalysis.Runs.P2SignStretchPairs

/-! Correction 151. Only genuine pairs are tested. The active flag also
allows a limit pair whose plus part remains empty under the omega map. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.BlockCriterion
open Ordinal _root_.Order Dissertation.B045 Stretch

variable {k t : Ordinal.{u}}

theorem fixed_mul (hk : 0 < k) :
    k*t = t ↔ ∃ r, t = k ^ omega0 * r := by
  have e : k * k ^ omega0 = k ^ omega0 := by
    calc
      _ = k ^ (1+omega0) := by rw [opow_add,opow_one]
      _ = _ := by rw [one_add_omega0]
  constructor
  · intro p
    rcases (one_le_iff_pos.mpr hk).eq_or_lt with rfl|g
    · exact ⟨t,by simp⟩
    let q := k ^ omega0
    have m : k * (t % q) = t % q := by
      have l := congrArg (k * ·) (Ordinal.div_add_mod t q)
      dsimp only at l
      rw [mul_add,← mul_assoc,show k*q = q from e,p] at l
      exact (Ordinal.add_left_cancel _).mp (l.trans (Ordinal.div_add_mod t q).symm)
    have z : t % q = 0 := by
      by_contra h
      exact (Ordinal.mod_lt t (opow_pos _ hk).ne').not_le
        (pow_bound (Ordinal.pos_iff_ne_zero.mpr h) g m.le)
    exact ⟨t/q,by simpa only [z,add_zero] using (Ordinal.div_add_mod t q).symm⟩
  rintro ⟨r,rfl⟩
  rw [← mul_assoc,e]

variable (x y : Surreal.{u})

def earlier (i : Ordinal.{u}) := ⨆ j : Set.Iio i, alpha x j

theorem extensional (c : phi y = phi x)
    (h : ∀ i < phi x, alpha y i = alpha x i ∧ beta y i = beta x i) : y = x := by
  have p (i) : alpha y i = alpha x i ∧ beta y i = beta x i := by
    rcases lt_or_ge i (phi x) with l|l
    · exact h i l
    have u := zero_padding y (c.trans_le l)
    have v := zero_padding x l
    exact ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩
  have a := funext fun i => (p i).1
  have b := funext fun i => (p i).2
  have e := reconstruction y
  rw [a,b,c,reconstruction] at e
  exact e.symm

theorem criterion (active : Ordinal.{u} → Prop) (g h : Ordinal.{u} → Ordinal.{u})
    (normal : IsNormal g) (powers : ∀ i, ∃ j : Ordinal.{u}, g i = omega0 ^ j)
    (positive : ∀ i, 0 < h i)
    (law : ∀ i < min (phi x) (phi y),
      (active i → alpha y i = g (gamma x i)) ∧
      (¬ active i → alpha y i = 0 ∧ alpha x i = 0) ∧
      beta y i = h (gamma x i) * beta x i) :
    y = x ↔ phi y = phi x ∧ ∀ i < phi x,
      (active i → g (alpha x i) = alpha x i ∧ earlier x i < alpha x i) ∧
      ∃ r, beta x i = h (gamma x i) ^ omega0 * r := by
  constructor
  · rintro rfl
    simp only [min_self] at law
    refine ⟨rfl,fun i l => ⟨fun a => ?_,(fixed_mul (positive _)).mp (law i l).2.2.symm⟩⟩
    have e := (law i l).1 a
    have eq : gamma y i = alpha y i :=
      le_antisymm (normal.le_apply.trans_eq e.symm) (by rw [gamma,sum_succ]; exact Ordinal.le_add_left _ _)
    refine ⟨by rw [← eq]; exact e.symm.trans eq.symm,?_⟩
    have v : earlier y i ≤ ordinalSum (alpha y) i := by
      apply Ordinal.iSup_le
      intro j
      have u := sum_mono (alpha y) (succ_le_iff.mpr j.property)
      rw [sum_succ] at u
      exact (Ordinal.le_add_left _ _).trans u
    apply v.trans_lt
    have pos : 0 < alpha y i := by
      obtain ⟨j,p⟩ := powers (gamma y i)
      rw [e,p]; exact opow_pos _ omega0_pos
    rw [← eq] at pos ⊢
    rw [gamma,sum_succ]
    exact lt_add_of_pos_right _ (eq ▸ pos)
  rintro ⟨c,p⟩
  rw [c,min_self] at law
  have eq (i) (l : i < phi x) : gamma x i = alpha x i ∨ ¬ active i := by
    by_cases a : active i
    · left
      induction i using Ordinal.lt_wf.induction with
      | h i ih =>
        obtain ⟨fix,large⟩ := (p i l).1 a
        obtain ⟨j,e⟩ := powers (alpha x i)
        have w := fix.symm.trans e
        have bound : ordinalSum (alpha x) i ≤ earlier x i := by
          suffices u : ∀ t ≤ i, ordinalSum (alpha x) t ≤ earlier x i from u i le_rfl
          intro t le
          induction t using Ordinal.limitRecOn with
          | H₁ => rw [sum_zero]; exact Ordinal.zero_le _
          | H₂ t v =>
            have lt := succ_le_iff.mp le
            by_cases b : active t
            · exact (ih t lt (lt.trans l) b).trans_le
                (Ordinal.le_iSup (fun k : Set.Iio i => alpha x k) ⟨t,lt⟩)
            rw [sum_succ,((law t (lt.trans l)).2.1 b).2,add_zero]
            exact v lt.le
          | H₃ t lim v =>
            rw [sum_limit _ _ lim]
            exact Ordinal.iSup_le fun k => v k k.property (k.property.le.trans le)
        rw [gamma,sum_succ,w,add_omega0_opow ((bound.trans_lt large).trans_eq w)]
    exact Or.inr a
  apply extensional x y c
  intro i l
  obtain ⟨u,v,w⟩ := law i l
  refine ⟨?_,w.trans ((fixed_mul (positive _)).mpr (p i l).2)⟩
  by_cases a : active i
  · rw [u a,(eq i l).resolve_right (not_not.mpr a),((p i l).1 a).1]
  exact (v a).1.trans (v a).2.symm

end Dissertation.Phase2.Signs.BlockCriterion
