import SurrealAnalysis.Ordinals.Selectors
import SurrealAnalysis.Ordinals.OmegaExamples

/-! B094. Endpoints can lie in any linear order into which the carrier
embeds. The counterexample works even if constancy is tested only inside
the interval. No density or completeness of the endpoint order is used. -/
noncomputable section
universe u v
namespace Dissertation.Selectors
open Ordinal Dissertation.SurdReview Dissertation.CutReview Dissertation.B060

variable {E : Type v} [LinearOrder E] {K : Set Surreal.{u}}

def StrictTest (e : K → E) (f : Surreal.{u} → Surreal.{u}) (a b d : K) :=
  (∀ x y : K, a < x → x < b → a < y → y < b → f x = f y) ∨
  ∃ (m : ℕ) (p : ℕ → E), p 0 = e a ∧ p m = e b ∧
    ∀ i < m, p i < p (i+1) ∧
     ((∀ x : K, p i < e x → e x < p (i+1) → f x > d.val) ∨
      (∀ x : K, p i < e x → e x < p (i+1) → f x < d.val))

/-- A strictly increasing list of level points starting at a forces
the ith endpoint below or at the ith point. The last endpoint cannot fit. -/
theorem plateau {e : K → E} (he : StrictMono e) {f : Surreal.{u} → Surreal.{u}}
    {a b d : K} (s : ℕ → K) (first : s 0 = a)
    (inc : ∀ n, s n < s (n+1)) (last : ∀ n, s n < b)
    (level : ∀ n, f (s (n+1)) = d.val)
    (y : K) (lo : a < y) (hi : y < b) (off : f y ≠ d.val) :
    ¬ StrictTest e f a b d := by
  rintro (c|⟨m,p,start,stop,cells⟩)
  · exact off ((c y (s 1) lo hi (first ▸ inc 0) (last 1)).trans (level 0))
  have bound (i : ℕ) (h : i ≤ m) : p i ≤ e (s i) := by
    induction i with
    | zero => rw [start,first]
    | succ i ih =>
      have l := (ih (Nat.le_of_succ_le h)).trans_lt (he (inc i))
      apply le_of_not_gt
      intro r
      rcases (cells i h).2 with pos|neg
      · exact (pos _ l r).ne (level i).symm
      · exact (neg _ l r).ne (level i)
  exact (he (last m)).not_le (stop ▸ bound m le_rfl : e b ≤ e (s m))

/-- Start at -1 and stay in the negative plateau, strictly increasing. -/
def point (n : ℕ) : Surreal.{u} := -omegaMap (-toSurreal (n : Ordinal.{u}))

theorem point_small (g : Ordinal.{u}) (n : ℕ) : length (point n) < eps g := by
  have w : omega0 < eps g := by
    simpa only [opow_one,eps_omega_fixed] using
      (isNormal_opow one_lt_omega0).strictMono (one_lt_phi (a := 1) zero_lt_one g)
  rw [point,length_neg]
  apply (omega_upper _).trans_lt
  rw [length_neg,length_ordinal]
  exact ((isNormal_opow one_lt_omega0).strictMono
    ((nat_lt_omega0 n).trans w)).trans_eq (eps_omega_fixed g)

theorem step_obstruction (g : Ordinal.{u})
    (contains : ∀ x, length x < eps g → x ∈ K) {e : K → E} (he : StrictMono e) :
    ∃ a b d : K, a.val = -1 ∧ b.val = 1 ∧ d.val = 0 ∧ a < b ∧ ¬ StrictTest e step a b d := by
  let s := fun n : ℕ => (⟨point n,contains _ (point_small g n)⟩ : K)
  let b : K := ⟨1,contains 1 (by rw [← emb_unit,length_ordinal]; exact one_lt_phi zero_lt_one g)⟩
  let d : K := ⟨0,contains 0 (by rw [length_zero]; exact phi_pos zero_lt_one g)⟩
  have l (n : ℕ) : s n < d := neg_lt_zero.mpr (Dissertation.B047.onto _).choose.pos
  have h : d < b := (zero_lt_one : (0 : Surreal.{u}) < 1)
  refine ⟨s 0,b,d,?_,rfl,rfl,(l 0).trans h,?_⟩
  · change point 0 = -1
    rw [point,Nat.cast_zero,Dissertation.B049.emb_zero,neg_zero,om_zero]
  apply plateau he s rfl _ (fun n => (l n).trans h) _ d (l 0) h
  · change step 0 ≠ (0 : Surreal.{u})
    simp [step]
  · intro n
    change point n < point (n+1)
    exact neg_lt_neg (om_strict (neg_lt_neg (toSurreal.strictMono
      (Nat.cast_lt.mpr (Nat.lt_succ_self n)))))
  · intro n
    exact if_pos (show (s (n+1)).val < 0 from l _)

theorem tree_failure (g : Ordinal.{u}) {e : {x : Surreal.{u} | length x < eps g} → E}
    (he : StrictMono e) :
    ∃ a b d, a.val = -1 ∧ b.val = 1 ∧ d.val = 0 ∧ a < b ∧ ¬ StrictTest e step a b d :=
  step_obstruction g (fun _ h => h) he

theorem ambient_failure {e : ↥(Set.univ : Set Surreal.{u}) → E} (he : StrictMono e) :
    ∃ a b d, a.val = -1 ∧ b.val = 1 ∧ d.val = 0 ∧ a < b ∧ ¬ StrictTest e step a b d :=
  step_obstruction 0 (fun x _ => Set.mem_univ x) he

end Dissertation.Selectors
