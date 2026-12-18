import SurrealAnalysis.Ranks.P2SignStep

/-! Indicator terms in the exact individual grammar. The rank-zero
assertion about an arbitrary subset uses only the two output values. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

open Compounds.Syntax (Generated generated_step)
open Dissertation.Selectors (step diff high low binary)
open scoped Classical Dissertation.Phase2.Cuesta

theorem q_bounds (x : Surreal.{u}) :
    (x < 0 → -1 < x/(1+x^2) ∧ x/(1+x^2) < 0) ∧
    (0 ≤ x → 0 ≤ x/(1+x^2) ∧ x/(1+x^2) < 1) := by
  have p : 0 < 1+x^2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  constructor
  · intro h
    refine ⟨(lt_div_iff₀ p).mpr ?_, div_neg_of_neg_of_pos h p⟩
    nlinarith [sq_nonneg (2*x+1)]
  · intro h
    refine ⟨div_nonneg h p.le,(div_lt_iff₀ p).mpr ?_⟩
    nlinarith [sq_nonneg (2*x-1)]

def chi (s : Set Surreal.{u}) : Unary.{u} := fun x => if x ∈ s then 1 else 0

variable (a b : Surreal.{u}) (s t : Set Surreal.{u})

theorem ray_ge : chi (Set.Ici a) = fun x => step (x-a) := by
  funext x
  rcases lt_or_ge x a with l|h
  · simp [chi,step,l.not_le,l]
  · simp [chi,step,h,not_lt_of_ge h]

theorem ray_le : chi (Set.Iic a) = fun x => step (a-x) := by
  funext x
  rcases lt_or_ge a x with l|h
  · simp [chi,step,l.not_le,l]
  · simp [chi,step,h,not_lt_of_ge h]

theorem ray_gt : chi (Set.Ioi a) = fun x => 1-step (a-x) := by
  funext x
  rcases lt_or_ge a x with l|h
  · simp [chi,step,l]
  · simp [chi,step,not_lt_of_ge h]

theorem ray_lt : chi (Set.Iio a) = fun x => 1-step (x-a) := by
  funext x
  rcases lt_or_ge x a with l|h
  · simp [chi,step,l]
  · simp [chi,step,not_lt_of_ge h]

theorem intersect : chi (s ∩ t) = chi s * chi t := by
  funext x
  by_cases h : x ∈ s <;> simp [chi,h]

theorem singleton : chi {a} = chi (Set.Iic a) * chi (Set.Ici a) := by
  rw [← intersect]
  apply congrArg chi
  ext x
  simp [le_antisymm_iff]

theorem except : chi ({a}ᶜ) = chi (Set.Iio a) + chi (Set.Ioi a) := by
  funext x
  rcases lt_trichotomy x a with l|e|g
  · simp [chi,l,l.asymm,l.ne]
  · simp [chi,e]
  · simp [chi,g,g.asymm,g.ne']

theorem finite (v : Finset Surreal.{u}) :
    chi (v : Set Surreal.{u}) = ∑ x ∈ v, chi {x} := by
  funext y
  simp [chi,Finset.sum_apply,eq_comm]

def Writable (s : Set Surreal.{u}) := Generated (liftOne (chi s))

theorem writable_ge : Writable (Set.Ici a) := by
  unfold Writable
  rw [ray_ge]
  exact .comp (a := fun _ x => x 0 - a) generated_step
    (fun _ => Generated.sub (.coord _) (.literal _))

theorem writable_le : Writable (Set.Iic a) := by
  unfold Writable
  rw [ray_le]
  exact .comp (a := fun _ x => a - x 0) generated_step
    (fun _ => Generated.sub (.literal _) (.coord _))

theorem writable_gt : Writable (Set.Ioi a) := by
  have h := writable_le a
  unfold Writable at h ⊢
  rw [ray_le] at h
  rw [ray_gt]
  exact Generated.sub (.literal _) h

theorem writable_lt : Writable (Set.Iio a) := by
  have h := writable_ge a
  unfold Writable at h ⊢
  rw [ray_ge] at h
  rw [ray_lt]
  exact Generated.sub (.literal _) h

theorem writable_single : Writable {a} := by
  unfold Writable
  rw [singleton]
  exact Generated.mul (writable_le a) (writable_ge a)

theorem writable_except : Writable ({a}ᶜ) := by
  unfold Writable
  rw [except]
  exact Generated.add (writable_lt a) (writable_gt a)

theorem writable_inter {s t : Set Surreal.{u}} (hs : Writable s) (ht : Writable t) :
    Writable (s ∩ t) := by
  unfold Writable
  rw [intersect]
  exact Generated.mul hs ht

theorem writable_intervals :
    Writable (Set.Icc a b) ∧ Writable (Set.Ico a b) ∧
    Writable (Set.Ioc a b) ∧ Writable (Set.Ioo a b) :=
  ⟨writable_inter (writable_ge a) (writable_le b),writable_inter (writable_ge a) (writable_lt b),
    writable_inter (writable_gt a) (writable_le b),writable_inter (writable_gt a) (writable_lt b)⟩

theorem finite_sum {I : Type*} (v : Finset I) (g : I → Unary.{u})
    (h : ∀ i ∈ v, Generated (liftOne (g i))) : Generated (liftOne (∑ i ∈ v, g i)) := by
  induction v using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .literal 0
  | @insert i v l ih =>
    rw [Finset.sum_insert l]
    exact Generated.add (h _ (Finset.mem_insert_self _ _))
      (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

theorem writable_finite (v : Finset Surreal.{u}) : Writable (v : Set Surreal.{u}) := by
  unfold Writable
  rw [finite]
  exact finite_sum _ _ (fun _ _ => writable_single _)

theorem finite_mask {I : Type*} (v : Finset I) (g : I → Unary.{u}) (s : I → Set Surreal.{u})
    (h : ∀ i ∈ v, Generated (liftOne (g i))) (w : ∀ i ∈ v, Writable (s i)) :
    Generated (liftOne (∑ i ∈ v, g i * chi (s i))) :=
  finite_sum v _ (fun i t => Generated.mul (h i t) (w i t))

theorem chi_ranks : VR (chi s) = 0 ∧ BVR (chi s) = 0 ∧
    ∀ d, PVR (chi s) d = 0 ∧ PBVR (chi s) d = 0 := by
  have l : ∀ d, Preserves (chi s) (eps d) := by
    intro d x _
    rw [chi]
    split
    · rw [← emb_unit,length_ordinal]
      exact one_lt_phi zero_lt_one d
    rw [length_zero]
    exact phi_pos zero_lt_one d
  obtain ⟨b,v⟩ := rank_zero _ l
  exact ⟨v,b,fun d => ⟨le_antisymm ((le_iSup (PVR _) d).trans_eq v) bot_le,
    le_antisymm ((le_iSup (PBVR _) d).trans_eq b) bot_le⟩⟩

theorem generated_selectors : Generated (binary diff.{u}) ∧ Generated (binary high.{u}) ∧
    Generated (binary low.{u}) := by
  have t : Generated (fun x : Inputs.{u} 2 => x 0 - x 1) := Generated.sub (.coord _) (.coord _)
  have e : Generated (binary diff.{u}) := Generated.mul t
    (.comp (a := fun _ x => x 0 - x 1) generated_step (fun _ => t))
  exact ⟨e,Generated.add (.coord 1) e,Generated.sub (.coord 0) e⟩

theorem diff_eq (x y : Surreal.{u}) : diff x y = if x < y then 0 else x-y := by
  simp only [diff,step,sub_neg]
  split <;> simp

end Dissertation.Phase2.Signs.Ranks
