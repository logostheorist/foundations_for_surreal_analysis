import SurrealAnalysis.ExponentTheory.P2WitnessShift

/-! Addendum 10. A shift works in a union precisely if it is
eventually a common shift in the stages. This proves a conditional
obstruction to recovery in the same language. No such chain, or
solution to the recovery question, is postulated. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language
variable {K : Type u} [LinearOrderedField K]

def Works (w : K → K) (x z r : K) :=
  0 < r → w (-r) < x * w z ∧ x * w z < w r

theorem normalized {w : K → K} (add : ∀ a b, w (a+b) = w a * w b)
    (pos : ∀ a, 0 < w a) {x : K} (p : 0 < x) (y : K) :
    Leading w x y ↔ ∀ r, Works w x (-y) r := by
  rw [Leading,abs_of_pos p,and_iff_right p.ne']
  constructor
  · intro h r hr
    have a := mul_lt_mul_of_pos_right ((h (y-r)).1 (sub_lt_self _ hr)) (pos (-y))
    have b := mul_lt_mul_of_pos_right ((h (y+r)).2 (lt_add_of_pos_right _ hr)) (pos (-y))
    rw [← add,show y-r + -y = -r by abel] at a
    rw [← add,show y+r + -y = r by abel] at b
    exact ⟨a,b⟩
  · intro h t
    constructor
    · intro l
      have a := (h (y-t) (sub_pos.mpr l)).1
      rw [neg_sub,sub_eq_add_neg,add] at a
      exact (mul_lt_mul_iff_of_pos_right (pos _)).mp a
    · intro l
      have a := (h (t-y) (sub_pos.mpr l)).2
      rw [sub_eq_add_neg,add] at a
      exact (mul_lt_mul_iff_of_pos_right (pos _)).mp a

theorem unique_common {w : K → K} (add : ∀ a b, w (a+b) = w a * w b)
    (pos : ∀ a, 0 < w a) {x : K} (p : 0 < x) {u v : K}
    (h : ∀ r, Works w x u r) (k : ∀ r, Works w x v r) : u = v :=
  neg_injective (leading_unique
    ((normalized add pos p (-u)).mpr (by rwa [neg_neg]))
    ((normalized add pos p (-v)).mpr (by rwa [neg_neg])))

variable [Ops K] {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : I → L.Substructure K)

def EventuallyWorks (x z : K) :=
  ∃ i, ∀ j ≥ i, x ∈ D j ∧ z ∈ D j ∧ ∀ r ∈ D j, Works Ops.W x z r

theorem stabilizes (inc : Monotone D) (cover : ∀ t, ∃ i, t ∈ D i) (x z : K) :
    EventuallyWorks D x z ↔ ∀ r, Works Ops.W x z r := by
  constructor
  · rintro ⟨i,p⟩ r
    obtain ⟨k,rk⟩ := cover r
    obtain ⟨j,l,h⟩ := exists_ge_ge i k
    exact (p j l).2.2 r (inc h rk)
  · intro p
    obtain ⟨i,a⟩ := cover x
    obtain ⟨k,b⟩ := cover z
    obtain ⟨j,l,h⟩ := exists_ge_ge i k
    exact ⟨j,fun _ t => ⟨inc (l.trans t) a,inc (h.trans t) b,fun r _ => p r⟩⟩

theorem recovery_obstruction [Nonempty I] (inc : Monotone D) (cover : ∀ t, ∃ i, t ∈ D i)
    (add : ∀ a b : K, Ops.W (a+b) = Ops.W a * Ops.W b)
    (pos : ∀ a : K, 0 < Ops.W a) {x : K} (p : 0 < x)
    (moves : ¬∃ z, EventuallyWorks D x z)
    (S : L.Theory) (ae : ∀ σ ∈ S, IsAE σ)
    (models : ∀ i, (D i) ⊨ S) : ¬(K ⊨ S → K ⊨ tau) := by
  intro recovers
  have dir : Directed (· ≤ ·) D := fun i j => by
    obtain ⟨k,a,b⟩ := exists_ge_ge i j
    exact ⟨k,inc a,inc b⟩
  obtain ⟨y,k⟩ := tau_iff.mp (recovers (directed_union D dir cover S ae models)) x
  exact moves ⟨-y,(stabilizes D inc cover _ _).mpr ((normalized add pos p _).mp (k p.ne'))⟩

end Dissertation.Phase2.Witness.Omega
