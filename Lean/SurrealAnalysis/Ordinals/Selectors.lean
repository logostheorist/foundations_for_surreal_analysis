import SurrealAnalysis.Adjunction.GeneticSyntax
import SurrealAnalysis.Cuts.BirthdayCuts

/-! B069, B070, B094. Use the actual surreal quotient and the finite-arity
presentation and level predicates. The division-free certificate for the
step is independent of the rational-option calculation. -/
noncomputable section
universe u
namespace Dissertation.Selectors
open Ordinal Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B025 Dissertation.B060
open scoped Classical

def step (x : Surreal.{u}) : Surreal.{u} := if x < 0 then 0 else 1

def single (x : Surreal.{u}) : Sides.{u} := ⟨{x},∅⟩

theorem single_spec (t : Surreal.{u}) : ∃! x, Presents (single t) x :=
  exists_value ⟨t+1,fun _ e => (show _ = t from e).trans_lt (lt_add_one _),
    fun _ h => False.elim h⟩

def above (t : Surreal.{u}) := (single_spec t).exists.choose

theorem above_presents (t : Surreal.{u}) : Presents (single t) (above t) :=
  (single_spec t).exists.choose_spec

theorem above_negative {t : Surreal.{u}} (h : t < 0) : above t = 0 := by
  apply unique_value (above_presents t)
  refine ⟨⟨fun _ e => (show _ = t from e).trans_lt h,fun _ c => False.elim c⟩,?_⟩
  intro y _
  rw [length_zero]
  exact Ordinal.zero_le _

theorem above_small {t : Surreal.{u}} (h : 0 ≤ t) (l : t < 1) : above t = 1 := by
  apply unique_value (above_presents t)
  refine ⟨⟨fun _ e => (show _ = t from e).trans_lt l,fun _ c => False.elim c⟩,?_⟩
  intro y hy
  rw [← emb_unit,length_ordinal,← Ordinal.succ_zero]
  apply Order.succ_le_iff.mpr
  apply toSurreal.lt_iff_lt.mp
  rw [Dissertation.B049.emb_zero]
  exact (h.trans_lt (hy.1 t rfl)).trans_le (le_length y)

/-- For any value satisfying the source's division equation, the source
cut computes the step. No division operation on the quotient is assumed. -/
theorem rational_cut (x q : Surreal.{u}) (eq : q * (1+x*x) = x) :
    0 < 1+x*x ∧ Presents (single q) (step x) := by
  have p : 0 < 1+x*x := add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg _)
  refine ⟨p,?_⟩
  suffices eqv : above q = step x by rw [← eqv]; exact above_presents q
  unfold step
  split
  next h =>
    apply above_negative
    exact lt_of_not_ge fun k => h.not_le ((mul_nonneg k p.le).trans_eq eq)
  next h =>
    refine above_small (le_of_not_gt fun k => h (eq ▸ mul_neg_of_neg_of_pos k p)) ?_
    have lt : x < 1+x*x := by
      rcases lt_or_ge x 1 with a|a
      · exact a.trans_le (le_add_of_nonneg_right (mul_self_nonneg _))
      · exact (show x ≤ x*x by simpa using mul_le_mul_of_nonneg_left a (zero_le_one.trans a)).trans_lt (lt_add_of_pos_left _ one_pos)
    exact lt_of_not_ge fun k =>
      lt.not_le ((le_mul_of_one_le_left p.le k).trans_eq eq)

private def ground (_ : ULift.{u} Unit) : Op.{u} 0 := fun _ => 0
private def noneUsed : Mask 1 := ⟨fun _ => False,fun _ => False⟩

private theorem single_admitted (p : Surreal.{u} → Surreal.{u})
    (ok : Expr (ar := fun _ => 0) ground (fun x => above (p (x 0))) noneUsed
      (fun x _ => p (x 0))) :
    Admitted (fun x : Inputs.{u} 1 => above (p (x 0))) := by
  let f := fun x : Inputs.{u} 1 => above (p (x 0))
  let l : Family (ar := fun _ => 0) ground f :=
    ⟨ULift.{u} Unit,fun _ => noneUsed,fun _ x _ => p (x 0),fun _ => ok⟩
  let r : Family (ar := fun _ => 0) ground f :=
    ⟨PEmpty,(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i)⟩
  have ev (x : Inputs.{u} 1) : Presents (cuts l r x) (f x) := by
    have e : cuts l r x = single (p (x 0)) := by
      unfold cuts single
      congr 1
      · ext y
        constructor
        · rintro ⟨a,rfl⟩
          rfl
        · rintro rfl
          exact ⟨⟨⟨()⟩,(fun i => False.elim i.property),(fun i => False.elim i.property)⟩,rfl⟩
      · ext y
        exact ⟨fun ⟨a,_⟩ => PEmpty.elim a.1,fun h => False.elim h⟩
    rw [e]
    exact above_presents _
  exact ⟨Presentation.adj (ar := fun _ => 0) (G := ground) (fun _ => .literal 0)
    ⟨l,r,fun x => (ev x).1,fun x => inverse_domination (ev x)⟩⟩

/-- Two polynomial Left terms suffice in successive adjunctions.
The first vanishes exactly when x is negative. -/
theorem step_identity (x : Surreal.{u}) :
    step x = 1 - above (0 - above x * above x) := by
  unfold step
  split
  next h =>
    rw [above_negative h,zero_mul,_root_.sub_zero,above_small le_rfl zero_lt_one,_root_.sub_self]
  next h =>
    have l : 0 < above x := (le_of_not_gt h).trans_lt ((above_presents x).1.1 x rfl)
    rw [above_negative (sub_neg.mpr (mul_pos l l)),_root_.sub_zero]

theorem step_admitted : Admitted (fun x : Inputs.{u} 1 => step (x 0)) := by
  obtain ⟨h⟩ := single_admitted (fun x : Surreal.{u} => x) (.coord 0)
  obtain ⟨s⟩ := single_admitted (fun x : Surreal.{u} => 0 - x*x)
    (.sub (.app ⟨()⟩ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)) (.mul (.coord 0) (.coord 0)))
  have e : (fun x : Inputs.{u} 1 => step (x 0)) =
      (fun x : Inputs.{u} 1 => 1 - above (0 - above (x 0)*above (x 0))) :=
    funext fun x => step_identity (x 0)
  rw [e]
  exact ⟨.sub (.literal 1) (.comp (a := fun _ x => above (x 0)) s (fun _ => h))⟩

theorem step_ranks : VR step.{u} = 0 ∧ BVR step.{u} = 0 := by
  have h : BVR step.{u} ≤ 0 := by
    apply (uniform_iff _ 0).mpr
    intro g x _
    unfold step
    split
    · rw [length_zero]
      exact phi_pos (Ordinal.succ_pos _) _
    · rw [← emb_unit,length_ordinal]
      exact one_lt_phi (Ordinal.succ_pos _) _
  exact ⟨((bridge _).1.trans h).antisymm bot_le,h.antisymm bot_le⟩

def merge (A B : Sides.{u}) : Sides.{u} := ⟨A.L ∪ B.L,A.R ∪ B.R⟩

theorem bad_max : ¬ Separated (merge (canonical (1 : Surreal.{u})) (canonical (-1))) := by
  have z (x : Surreal.{u}) (hx : x ≠ 0) : Prior 0 x :=
    ⟨⟨by change length 0 ≤ length x; rw [length_zero]; exact Ordinal.zero_le _,
       fun i hi => False.elim ((Ordinal.not_lt_zero i) (hi.trans_eq length_zero))⟩,hx.symm⟩
  intro sep
  exact lt_irrefl _ (sep 0 (.inl ⟨z 1 one_ne_zero,zero_lt_one⟩) 0
    (.inr ⟨z _ (neg_ne_zero.mpr one_ne_zero),neg_lt_zero.mpr zero_lt_one⟩))

def diff (x y : Surreal.{u}) := (x-y)*step (x-y)
def high (x y : Surreal.{u}) := y + diff x y
def low (x y : Surreal.{u}) := x - diff x y

def oldMin (x y : Surreal.{u}) :=
  x * (if 0 < diff y x then 1 else 0) + y * (if 0 < diff x y then 1 else 0) +
    x * (if diff y x = 0 then 1 else 0)

theorem old_min_cases (x y : Surreal.{u}) :
    oldMin x y = if y < x then x+y else x := by
  rcases lt_trichotomy x y with h|rfl|h
  · simp [oldMin,diff,step,sub_neg,sub_pos,h,not_lt.mpr h.le,(sub_pos.mpr h).ne']
  · simp [oldMin,diff]
  · simp [oldMin,diff,step,sub_neg,sub_pos,h,not_lt.mpr h.le,add_comm]

theorem bad_min : oldMin (2 : Surreal.{u}) 1 = 3 ∧ oldMin (2 : Surreal.{u}) 1 ≠ min 2 1 := by
  rw [old_min_cases,if_pos one_lt_two,min_eq_right one_lt_two.le]
  norm_num

theorem selectors (x y : Surreal.{u}) :
    high x y = max x y ∧ low x y = min x y := by
  rcases lt_or_ge x y with h|h
  · simp [high,low,diff,step,sub_neg.mpr h,max_eq_right h.le,min_eq_left h.le]
  · simp only [high,low,diff,step,if_neg (not_lt.mpr (sub_nonneg.mpr h)),mul_one,
      max_eq_left h,min_eq_right h,_root_.add_sub_cancel,sub_sub_cancel,and_self]

def binary (f : Surreal.{u} → Surreal.{u} → Surreal.{u}) : Op.{u} 2 := fun x => f (x 0) (x 1)

theorem admitted : Admitted (binary diff.{u}) ∧ Admitted (binary high.{u}) ∧
    Admitted (binary low.{u}) := by
  obtain ⟨u⟩ := step_admitted.{u}
  have a : Presentation (binary diff.{u}) :=
    .mul (.sub (.coord 0) (.coord 1))
      (.comp (a := fun _ x => x 0 - x 1) u (fun _ => .sub (.coord 0) (.coord 1)))
  exact ⟨⟨a⟩,⟨.add (.coord 1) a⟩,⟨.sub (.coord 0) a⟩⟩

theorem level_zero : Invariant (binary diff.{u}) 0 ∧ Invariant (binary high.{u}) 0 ∧
    Invariant (binary low.{u}) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro g x h
    simp only [binary,diff,step]
    split
    · rw [mul_zero,length_zero]
      exact phi_pos (Ordinal.succ_pos _) _
    · rw [mul_one]
      apply sub_closed _ (h 0) (h 1)
      rw [zero_add]
      exact eps_omega_fixed g
  · intro g x h
    rw [binary,(selectors _ _).1]
    exact (max_choice (x 0) (x 1)).elim (fun e => e.symm ▸ h 0) (fun e => e.symm ▸ h 1)
  · intro g x h
    rw [binary,(selectors _ _).2]
    exact (min_choice (x 0) (x 1)).elim (fun e => e.symm ▸ h 0) (fun e => e.symm ▸ h 1)

end Dissertation.Selectors
