import SurrealAnalysis.Gaps.Analytic

/-! A candidate replacement for the numerical convergence assertion after
Proposition 19. These are order limits of the day codes, not an assumption
about the dissertation's separate gap-valued limit operator. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

open Ordinal Endpoints
variable {X : Set Surreal.{u}} {H : Ordinal.{u} → Ordinal.{u}}

/-- Every sufficiently late sample is above the requested height. -/
def Final (H : Ordinal.{u} → Ordinal.{u}) :=
  ∀ b, ∃ i, ∀ j ≥ i, b ≤ H j

theorem veblen_final (a : Ordinal.{u}) : Final (phi a) :=
  fun b => ⟨b,fun _ h => h.trans ((Dissertation.B060.phi_normal a).strictMono.le_apply)⟩

def OrderLimit (f : Ordinal.{u} → Surreal.{u}) (a : Surreal.{u}) :=
  (∀ t < a, ∃ i, ∀ j ≥ i, t < f j) ∧
  (∀ t > a, ∃ i, ∀ j ≥ i, f j < t)

theorem eventual_comparison (h : Final H) (X : Set Surreal.{u}) (t : Surreal.{u}) :
    ∃ i, ∀ j ≥ i, (t < S X (H j) ↔ belowSup X t) ∧ t ≠ S X (H j) := by
  obtain ⟨B,e,k⟩ := uniform_stage X (length t + 1)
  obtain ⟨i,hi⟩ := h B
  refine ⟨i,fun j hj => ?_⟩
  have l := Order.lt_succ (length t)
  have d := l.trans_le (e.trans (hi j hj))
  exact ⟨(mark_test (under_lower X (H j)) d).trans (k _ (hi j hj) t l),different_days X _ d⟩

theorem sup_limit (h : Final H) :
    OrderLimit (fun j => S X (H j)) x ↔ IsLUB X x := by
  constructor
  · rintro ⟨l,r⟩
    apply endpoint.mpr
    intro t
    constructor
    · rintro ⟨y,hy,ty⟩
      apply lt_of_not_ge
      intro xt
      obtain ⟨z,xz,zy⟩ := dense (xt.trans_lt ty)
      obtain ⟨i,hi⟩ := r z xz
      obtain ⟨k,hk⟩ := eventual_comparison h X z
      exact (hi (max i k) (le_max_left _ _)).not_le
        (((hk _ (le_max_right _ _)).1.mpr ⟨y,hy,zy⟩).le)
    · intro tx
      obtain ⟨i,hi⟩ := l t tx
      obtain ⟨k,hk⟩ := eventual_comparison h X t
      exact (hk (max i k) (le_max_right _ _)).1.mp (hi _ (le_max_left _ _))
  · intro lub
    constructor
    · intro t l
      obtain ⟨i,hi⟩ := eventual_comparison h X t
      exact ⟨i,fun j hj => (hi j hj).1.mpr ((endpoint.mp lub t).mpr l)⟩
    · intro t l
      obtain ⟨i,hi⟩ := eventual_comparison h X t
      refine ⟨i,fun j hj => lt_of_le_of_ne (le_of_not_gt fun b => ?_) (hi j hj).2.symm⟩
      exact l.not_le (((endpoint.mp lub t).mp ((hi j hj).1.mp b)).le)

def reflected (X : Set Surreal.{u}) : Set Surreal.{u} := {y | -y ∈ X}
def M (X : Set Surreal.{u}) (T : Ordinal.{u}) := -S (reflected X) T

private theorem swapL {a b : Surreal.{u}} : a < -b ↔ b < -a := by
  rw [← neg_lt_neg_iff,neg_neg]

private theorem swapR {a b : Surreal.{u}} : -a < b ↔ -b < a := by
  rw [← neg_lt_neg_iff,neg_neg]

theorem inf_limit (h : Final H) :
    OrderLimit (fun j => M X (H j)) x ↔ IsGLB X x := by
  have lim : OrderLimit (fun j => M X (H j)) x ↔
      OrderLimit (fun j => S (reflected X) (H j)) (-x) := by
    constructor
    · rintro ⟨l,r⟩
      constructor
      · intro t a
        obtain ⟨i,hi⟩ := r (-t) (swapL.mp a)
        exact ⟨i,fun j hj => neg_lt_neg_iff.mp (hi j hj)⟩
      · intro t a
        obtain ⟨i,hi⟩ := l (-t) (swapR.mp a)
        exact ⟨i,fun j hj => neg_lt_neg_iff.mp (hi j hj)⟩
    · rintro ⟨l,r⟩
      constructor
      · intro t a
        obtain ⟨i,hi⟩ := r (-t) (neg_lt_neg a)
        exact ⟨i,fun j hj => swapL.mpr (hi j hj)⟩
      · intro t a
        obtain ⟨i,hi⟩ := l (-t) (neg_lt_neg a)
        exact ⟨i,fun j hj => swapR.mpr (hi j hj)⟩
  rw [lim,sup_limit h,endpoint,inf_endpoint]
  constructor
  · intro k t
    rw [← neg_lt_neg_iff (a := t) (b := x),← k (-t)]
    constructor
    · rintro ⟨y,hy,yt⟩
      exact ⟨-y,show - -y ∈ X by simpa using hy,neg_lt_neg yt⟩
    · rintro ⟨y,hy,ty⟩
      exact ⟨-y,hy,swapR.mp ty⟩
  · intro k t
    rw [swapL,← k (-t)]
    constructor
    · rintro ⟨y,hy,ty⟩
      exact ⟨-y,hy,neg_lt_neg ty⟩
    · rintro ⟨y,hy,yt⟩
      exact ⟨-y,show - -y ∈ X by simpa using hy,swapL.mpr yt⟩
end Dissertation.B025
