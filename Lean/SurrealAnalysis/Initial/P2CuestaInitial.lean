import SurrealAnalysis.Initial.P2CuestaIntervals
import SurrealAnalysis.Runs.P2SignReal
import Mathlib.Algebra.Ring.Subring.Basic

/-! Prefix closure under the ring operations, and the two initial casts.
Prefix closure here concerns all predecessors, including at limit birthdays. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

def Good (S : Set Surreal.{u}) (x : Surreal.{u}) : Prop :=
  ∀ y, Extends y x → y ∈ S

def Initial (S : Set Surreal.{u}) := ∀ x ∈ S, Good S x

theorem initial_iff (S : Set Surreal.{u}) : Initial S ↔ signTree.Initial S := by
  rw [Signs.Tree.initial_iff]
  constructor
  · exact fun h y hy x p => h y hy x p.1
  · intro h y hy x p
    by_cases e : x = y
    · exact e.symm ▸ hy
    exact h y hy x ⟨p,e⟩

variable {S T : Set Surreal.{u}}

theorem Good.mem (h : Good S x) : x ∈ S := h x (extends_refl _)

theorem Good.restrict (h : Good S x) (p : Extends y x) : Good S y :=
  fun z k => h z (extends_trans k p)

theorem Good.mono (h : Good S x) (le : S ⊆ T) : Good T x := fun y p => le (h y p)

theorem good_cut {A : Sides.{u}} (h : Presents A x) (m : x ∈ S)
    (l : ∀ z ∈ A.L, Good S z) (r : ∀ z ∈ A.R, Good S z) : Good S x := by
  intro y pre
  by_cases b : Between A y
  · exact (extends_antisymm pre (simplest h b)).symm ▸ m
  unfold Between at b
  rw [not_and_or] at b
  push_neg at b
  rcases b with ⟨z,k,j⟩|⟨z,k,j⟩
  · exact l z k y (interval_prefix j (h.1.1 _ k).le (extends_refl _) pre)
  · exact r z k y (interval_prefix (h.1.2 _ k).le j pre (extends_refl _))

theorem extends_neg (h : Extends x y) : Extends (-x) (-y) := by
  apply simplest (neg_uniform (canonical_presents x))
  constructor
  · rintro _ ⟨a,k,rfl⟩
    exact neg_lt_neg ((canonical_interval.2 h).2 a k)
  · rintro _ ⟨a,k,rfl⟩
    exact neg_lt_neg ((canonical_interval.2 h).1 a k)

theorem nat_prefix (n : ℕ) (p : Extends x (n : Surreal)) : ∃ m : ℕ, (m : Surreal) = x := by
  by_cases e : x = n
  · exact ⟨n,e.symm⟩
  have k : Prior x n := ⟨p,e⟩
  rw [← Tree.nat_eq] at k
  obtain ⟨i,l,rfl⟩ := Tree.ordinal_prior.1 k
  obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.1 (l.trans (Ordinal.nat_lt_omega0 _))
  exact ⟨m,(Tree.nat_eq _).symm⟩

theorem initial_integers : Initial (Set.range fun n : ℤ => (n : Surreal.{u})) := by
  rintro _ ⟨n,rfl⟩ y p
  dsimp at p
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_coe,Int.cast_natCast] at p
    obtain ⟨m,rfl⟩ := nat_prefix n p
    exact ⟨m,by simp⟩
  | negSucc n =>
    rw [Int.cast_negSucc] at p
    have k := extends_neg p
    rw [neg_neg] at k
    obtain ⟨m,e⟩ := nat_prefix (n+1) k
    exact ⟨-(m:ℤ),by simp [e]⟩

theorem initial_rationals : Initial (Set.range fun q : ℚ => (q : Surreal.{u})) := by
  rintro _ ⟨q,rfl⟩ y p
  by_cases e : y = (q : Surreal)
  · exact ⟨q,e.symm⟩
  have l := prior_shorter (show Prior y (q : Surreal) from ⟨p,e⟩)
  rw [← map_ratCast real] at l
  obtain ⟨r,⟨n,k,h⟩,rfl⟩ := (Facts.finite_iff_dyadic y).1 (l.trans_le (Facts.real_length _))
  refine ⟨(k:ℚ)/2^n,?_⟩
  have a : r = (k:ℝ)/2^n := (eq_div_iff (by positivity)).2 h
  rw [a]
  simp [show real (2 : ℝ) = (2 : Surreal.{u}) by simpa using map_natCast real (2 : ℕ)]

variable {G : AddSubgroup Surreal.{u}}

theorem good_zero (G : AddSubgroup Surreal.{u}) : Good G 0 := by
  intro t p
  exact (extends_antisymm p (zero_prefix t)).symm ▸ G.zero_mem

theorem good_neg (h : Good G x) : Good G (-x) := by
  intro t p
  have k := extends_neg p
  rw [neg_neg] at k
  simpa using G.neg_mem (h _ k)

theorem good_sum (p : Good G x) (q : Good G y) : Good G (x+y) := by
  induction x using (InvImage.wf length Ordinal.lt_wf).induction generalizing y with
  | h x ih =>
    induction y using (InvImage.wf length Ordinal.lt_wf).induction with
    | h y jh =>
      apply good_cut (sum_uniform (canonical_presents x) (canonical_presents y))
        (G.add_mem p.mem q.mem)
      · rintro _ (⟨a,k,rfl⟩|⟨b,k,rfl⟩)
        · exact ih a (prior_shorter k.1) (p.restrict k.1.1) q
        · exact jh b (prior_shorter k.1) (q.restrict k.1.1)
      · rintro _ (⟨a,k,rfl⟩|⟨b,k,rfl⟩)
        · exact ih a (prior_shorter k.1) (p.restrict k.1.1) q
        · exact jh b (prior_shorter k.1) (q.restrict k.1.1)

theorem good_product (mul : ∀ a ∈ S, ∀ b ∈ T, a*b ∈ G) (p : Good S x) (q : Good T y) :
    Good G (x*y) := by
  induction x using (InvImage.wf length Ordinal.lt_wf).induction generalizing y with
  | h x ih =>
    induction y using (InvImage.wf length Ordinal.lt_wf).induction with
    | h y jh =>
      have c (a b) (l : Prior a x) (r : Prior b y) : Good G (corner x y a b) := by
        have v := ih a (prior_shorter l) (p.restrict l.1) q
        have w := jh b (prior_shorter r) (q.restrict r.1)
        have t := ih a (prior_shorter l) (p.restrict l.1) (q.restrict r.1)
        rw [corner,sub_eq_add_neg]
        exact good_sum (good_sum v w) (good_neg t)
      apply good_cut (product_uniform (canonical_presents x) (canonical_presents y))
        (mul _ p.mem _ q.mem)
      · rintro _ ⟨a,b,⟨l,r⟩|⟨l,r⟩,rfl⟩ <;> exact c a b l.1 r.1
      · rintro _ ⟨a,b,⟨l,r⟩|⟨l,r⟩,rfl⟩ <;> exact c a b l.1 r.1

end Dissertation.Phase2.Cuesta.Ehrlich
