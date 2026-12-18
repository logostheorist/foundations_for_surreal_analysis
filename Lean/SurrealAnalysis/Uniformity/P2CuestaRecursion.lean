import SurrealAnalysis.Fields.P2CuestaField

/-!
The four reciprocal terms in §3.1, with the corrected first Right term
from Correction 28. Generated is the least relation containing zero as a
Left option and closed under the four displayed rules. True indexes Left.
The input presentation need not be timely for value uniformity.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Inverse
open Dissertation.SurdReview
open Dissertation.B025 (separated exists_value)
open Dissertation.Phase2.Arithmetic (product product_uniform opposite neg_uniform)

def step (x a b : Surreal.{u}) := (1 + (a-x)*b) / a

inductive Generated (A : Sides.{u}) (x : Surreal.{u}) : Bool → Surreal.{u} → Prop
  | zero : Generated A x true 0
  | rl {a b} : a ∈ A.R → Generated A x true b → Generated A x true (step x a b)
  | lr {a b} : a ∈ A.L → 0 < a → Generated A x false b → Generated A x true (step x a b)
  | ll {a b} : a ∈ A.L → 0 < a → Generated A x true b → Generated A x false (step x a b)
  | rr {a b} : a ∈ A.R → Generated A x false b → Generated A x false (step x a b)

def options (A : Sides.{u}) (x : Surreal.{u}) : Sides.{u} :=
  ⟨Generated A x true, Generated A x false⟩

variable {A : Sides.{u}} {x y a b : Surreal.{u}}

theorem step_eq (ha : 0 < a) (x b : Surreal.{u}) :
    a * step x a b + x*b - a*b = 1 := by
  rw [step,mul_div_cancel₀ _ ha.ne']
  ring

private theorem identity_step (ha : 0 < a) (x b : Surreal.{u}) :
    a * (x * step x a b - 1) = (a-x)*(x*b-1) := by
  rw [mul_sub, mul_left_comm, step,mul_div_cancel₀ _ ha.ne']
  ring

theorem signed (hx : 0 < x) (h : Presents A x) {s : Bool} (g : Generated A x s b) :
    if s then x*b < 1 else 1 < x*b := by
  induction g with
  | zero => simp
  | @rl a b ar _ ih =>
    have t := h.1.2 _ ar
    have ha := hx.trans t
    change x*b < 1 at ih
    have q := mul_neg_of_pos_of_neg (sub_pos.mpr t) (sub_neg.mpr ih)
    rw [← identity_step ha] at q
    exact sub_neg.mp ((mul_lt_mul_iff_of_pos_left ha).mp (by rw [mul_zero]; exact q))
  | @lr a b al ha _ ih =>
    change 1 < x*b at ih
    have q := mul_neg_of_neg_of_pos (sub_neg.mpr (h.1.1 _ al)) (sub_pos.mpr ih)
    rw [← identity_step ha] at q
    exact sub_neg.mp ((mul_lt_mul_iff_of_pos_left ha).mp (by rw [mul_zero]; exact q))
  | @ll a b al ha _ ih =>
    change x*b < 1 at ih
    have q := mul_pos_of_neg_of_neg (sub_neg.mpr (h.1.1 _ al)) (sub_neg.mpr ih)
    rw [← identity_step ha] at q
    exact sub_pos.mp ((mul_lt_mul_iff_of_pos_left ha).mp (by rw [mul_zero]; exact q))
  | @rr a b ar _ ih =>
    have t := h.1.2 _ ar
    have ha := hx.trans t
    change 1 < x*b at ih
    have q := mul_pos (sub_pos.mpr t) (sub_pos.mpr ih)
    rw [← identity_step ha] at q
    exact sub_pos.mp ((mul_lt_mul_iff_of_pos_left ha).mp (by rw [mul_zero]; exact q))

theorem brackets (hx : 0 < x) (h : Presents A x) : Between (options A x) x⁻¹ := by
  constructor
  · intro b hb
    apply (mul_lt_mul_iff_of_pos_left hx).mp
    rw [mul_inv_cancel₀ hx.ne']
    exact signed hx h (show Generated A x true b from hb)
  · intro b hb
    apply (mul_lt_mul_iff_of_pos_left hx).mp
    rw [mul_inv_cancel₀ hx.ne']
    exact signed hx h (show Generated A x false b from hb)

theorem one_between (hx : 0 < x) (h : Presents A x) (k : Between (options A x) y) :
    Between (product A (options A x) x y) 1 := by
  have lower (a b) (ha : 0 < a) (hb : Generated A x false (step x a b)) :
      a*y+x*b-a*b < 1 := by
    have v := mul_lt_mul_of_pos_left (k.2 _ hb) ha
    linarith only [v,step_eq ha x b]
  have upper (a b) (ha : 0 < a) (hb : Generated A x true (step x a b)) :
      1 < a*y+x*b-a*b := by
    have v := mul_lt_mul_of_pos_left (k.1 _ hb) ha
    linarith only [v,step_eq ha x b]
  constructor
  · rintro _ ⟨a,b,(⟨al,bl⟩|⟨ar,br⟩),rfl⟩
    · rcases le_or_gt a 0 with l|l
      · have v := mul_le_mul_of_nonpos_left (k.1 _ bl).le l
        have p : x*b < 1 := signed hx h (show Generated A x true b from bl)
        unfold Arithmetic.corner
        linarith only [v,p]
      · exact lower a b l (.ll al l bl)
    · exact lower a b (hx.trans (h.1.2 _ ar)) (.rr ar br)
  · rintro _ ⟨a,b,(⟨al,br⟩|⟨ar,bl⟩),rfl⟩
    · rcases le_or_gt a 0 with l|l
      · have v := mul_le_mul_of_nonpos_left (k.2 _ br).le l
        have p : 1 < x*b := signed hx h (show Generated A x false b from br)
        unfold Arithmetic.corner
        linarith only [v,p]
      · exact upper a b l (.lr al l br)
    · exact upper a b (hx.trans (h.1.2 _ ar)) (.rl ar bl)

theorem reciprocal_uniform (hx : 0 < x) (h : Presents A x) : Presents (options A x) x⁻¹ := by
  obtain ⟨y,p,_⟩ := exists_value ⟨_,brackets hx h⟩
  have hy : 0 < y := p.1.1 0 Generated.zero
  have q := product_uniform h p
  have e := positive_day_one (mul_pos hx hy) (q.2 _ (one_between hx h p.1))
  exact ((mul_eq_one_iff_inv_eq₀ hx.ne').mp e).symm ▸ p

theorem negative_uniform (hx : x < 0) (h : Presents A x) :
    Presents (opposite (options (opposite A) (-x))) x⁻¹ := by
  have p := neg_uniform (reciprocal_uniform (neg_pos.mpr hx) (neg_uniform h))
  rwa [← neg_inv,neg_neg] at p

theorem small_options (A : Sides.{u}) [Small.{u} A.L] [Small.{u} A.R] (x : Surreal.{u}) :
    Small.{u} (options A x).L ∧ Small.{u} (options A x).R := by
  let E := A.L ∪ A.R
  letI : Small.{u} E := small_union _ _
  let e := equivShrink.{u} E
  let run (w : List (Shrink.{u} E)) := w.foldr (fun i b => step x (e.symm i).val b) 0
  have closed {a b} (ha : a ∈ E) (hb : b ∈ Set.range run) : step x a b ∈ Set.range run := by
    obtain ⟨w,rfl⟩ := hb
    refine ⟨e ⟨a,ha⟩ :: w, ?_⟩
    simp [run]
  have mem {s b} (g : Generated A x s b) : b ∈ Set.range run := by
    induction g with
    | zero => exact ⟨[],rfl⟩
    | rl h _ ih | rr h _ ih => exact closed (.inr h) ih
    | lr h _ _ ih | ll h _ _ ih => exact closed (.inl h) ih
  exact ⟨small_subset (s := Set.range run) (fun _ h => mem h),
         small_subset (s := Set.range run) (fun _ h => mem h)⟩

end Dissertation.Phase2.Cuesta.Inverse
