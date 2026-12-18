import SurrealAnalysis.Fields.P2CuestaRealClosed

/-! Polynomial signs along nets approaching a cut in a small initial field.
Only finitely many option inequalities are needed for any one comparison. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
open Polynomial Filter
variable {x : Surreal.{u}} {F : Subfield Surreal.{u}} {ι : Type v}
  {l : Filter ι} {a : ι → Surreal.{u}}

structure Approaches (F : Subfield Surreal.{u}) (x : Surreal.{u})
    (l : Filter ι) (a : ι → Surreal.{u}) : Prop where
  left : ∀ b : F, b.val < x → ∀ᶠ i in l, b.val < a i
  right : ∀ b : F, x < b.val → ∀ᶠ i in l, a i < b.val

theorem net_options (s : First F x) (m : Approaches F x l a) (n : ℕ) :
    ∃ A : Sides.{u}, Presents A (x^(n+1)) ∧
      (∀ b ∈ A.L, ∃ p : F[X], p.natDegree < n+1 ∧ p.eval₂ F.subtype x = b ∧
        ∀ᶠ i in l, p.eval₂ F.subtype (a i) < (a i)^(n+1)) ∧
      (∀ b ∈ A.R, ∃ p : F[X], p.natDegree < n+1 ∧ p.eval₂ F.subtype x = b ∧
        ∀ᶠ i in l, (a i)^(n+1) < p.eval₂ F.subtype (a i)) := by
  induction n with
  | zero =>
    simp only [zero_add,pow_one]
    refine ⟨canonical x,canonical_presents x,?_,?_⟩
    · intro b hb
      let q : F := ⟨b,s b hb.1⟩
      exact ⟨C q,by simp,eval₂_C _ _,by simpa using m.left q hb.2⟩
    · intro b hb
      let q : F := ⟨b,s b hb.1⟩
      exact ⟨C q,by simp,eval₂_C _ _,by simpa using m.right q hb.2⟩
  | succ n ih =>
    obtain ⟨B,hB,ll,r⟩ := ih
    rw [pow_succ' x (n+1)]
    refine ⟨_,product_uniform (canonical_presents x) hB,?_,?_⟩
    · rintro _ ⟨b,z,⟨hb,hz⟩|⟨hb,hz⟩,rfl⟩
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := ll _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        filter_upwards [m.left q hb.2,k] with i h hk
        rw [← sub_pos,trial_difference]
        exact mul_pos (sub_pos.2 h) (sub_pos.2 hk)
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := r _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        filter_upwards [m.right q hb.2,k] with i h hk
        rw [← sub_pos,trial_difference]
        exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 hk)
    · rintro _ ⟨b,z,⟨hb,hz⟩|⟨hb,hz⟩,rfl⟩
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := r _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        filter_upwards [m.left q hb.2,k] with i h hk
        rw [← sub_neg,trial_difference]
        exact mul_neg_of_pos_of_neg (sub_pos.2 h) (sub_neg.2 hk)
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := ll _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        filter_upwards [m.right q hb.2,k] with i h hk
        rw [← sub_neg,trial_difference]
        exact mul_neg_of_neg_of_pos (sub_neg.2 h) (sub_pos.2 hk)

def NetAgree (F : Subfield Surreal.{u}) (x : Surreal.{u})
    (l : Filter ι) (a : ι → Surreal.{u}) (n : ℕ) :=
  ∀ p : F[X], p.natDegree ≤ n →
    ∀ᶠ i in l, 0 < p.eval₂ F.subtype x ↔ 0 < p.eval₂ F.subtype (a i)

theorem NetAgree.lt {n : ℕ} (e : NetAgree F x l a n)
    {p q : F[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    ∀ᶠ i in l, p.eval₂ F.subtype x < q.eval₂ F.subtype x ↔
      p.eval₂ F.subtype (a i) < q.eval₂ F.subtype (a i) := by
  simpa only [eval₂_sub,sub_pos] using e (q-p) ((natDegree_sub_le _ _).trans (max_le hq hp))

theorem net_power (f : Initial F) (s : First F x) (m : Approaches F x l a)
    {n : ℕ} (e : NetAgree F x l a n) (ind : x^(n+1) ∉ values F x n)
    {q : F[X]} (hq : q.natDegree ≤ n) :
    (q.eval₂ F.subtype x < x^(n+1) ∧ ∀ᶠ i in l, q.eval₂ F.subtype (a i) < (a i)^(n+1)) ∨
    (x^(n+1) < q.eval₂ F.subtype x ∧ ∀ᶠ i in l, (a i)^(n+1) < q.eval₂ F.subtype (a i)) := by
  obtain ⟨A,h,ll,r⟩ := net_options s m n
  have t := values_initial f s n _ (show q.eval₂ F.subtype x ∈ values F x n from ⟨q,hq,rfl⟩)
  have bad : ¬ Between A (q.eval₂ F.subtype x) := fun b => ind (t _ (simplest h b))
  unfold Between at bad
  rw [not_and_or] at bad
  push_neg at bad
  rcases bad with ⟨b,k,d⟩|⟨b,k,d⟩
  · obtain ⟨p,hp,rfl,g⟩ := ll b k
    refine Or.inl ⟨d.trans_lt (h.1.1 _ k),?_⟩
    filter_upwards [e.lt (Nat.le_of_lt_succ hp) hq,g] with i he hg
    exact (le_of_not_gt (mt he.2 (not_lt_of_ge d))).trans_lt hg
  · obtain ⟨p,hp,rfl,g⟩ := r b k
    refine Or.inr ⟨(h.1.2 _ k).trans_le d,?_⟩
    filter_upwards [e.lt hq (Nat.le_of_lt_succ hp),g] with i he hg
    exact hg.trans_le (le_of_not_gt (mt he.2 (not_lt_of_ge d)))

theorem net_agree (f : Initial F) (s : First F x) (m : Approaches F x l a)
    (r : Witness.Hull.RootClosed F) (nx : x ∉ F) (n : ℕ) : NetAgree F x l a n := by
  induction n with
  | zero =>
    intro p hp
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    exact Eventually.of_forall fun i => by rw [eval₂_C,eval₂_C]
  | succ n ih =>
    intro p hp
    rcases hp.eq_or_lt with h|h
    · have nz : p ≠ 0 := by rintro rfl; simp at h
      have d : (rest p).natDegree ≤ n := by simpa [h] using rest_degree p
      rcases net_power f s m ih (independent r le_rfl nx n) d with ⟨u,v⟩|⟨u,v⟩
      · filter_upwards [v] with i w
        rw [evaluated F.subtype x p nz,evaluated F.subtype (a i) p nz,h,
          mul_pos_iff_of_pos_right (sub_pos.2 u),mul_pos_iff_of_pos_right (sub_pos.2 w)]
      · filter_upwards [v] with i w
        rw [evaluated F.subtype x p nz,evaluated F.subtype (a i) p nz,h,
          ← neg_mul_neg (F.subtype p.leadingCoeff) (x^_ - _),
          ← neg_mul_neg (F.subtype p.leadingCoeff) ((a i)^_ - _),
          mul_pos_iff_of_pos_right (neg_pos.2 (sub_neg.2 u)),
          mul_pos_iff_of_pos_right (neg_pos.2 (sub_neg.2 w))]
    · exact ih p (Nat.le_of_lt_succ h)

end Dissertation.Phase2.Cuesta.Ehrlich
