import SurrealAnalysis.RecursiveBounds.P2SignAdmission

/-! Stages for the individual-adjunction grammar. The generation is the
minimum over this specific hierarchy. Compilation to the broader B050
language is used to prove boundedness, never to define this minimum. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Generation
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 (VR)
open Ordinal _root_.Order
variable {n k : ℕ} {a b : Ordinal.{u}} {f g : Op.{u} n}

def Fresh (S : Stock.{u}) : Stock.{u} := fun n f =>
  ∃ (I : Type u) (ar : I → ℕ) (G : ∀ i, Op.{u} (ar i)),
    (∀ i, S _ (G i)) ∧ ∃ T : Compounds.Syntax.Rule n ar, Compounds.Syntax.Accepted G T f

def step (a : Ordinal.{u}) (earlier : ∀ b < a, Stock.{u}) : Stock.{u} :=
  if a = 0 then Poly else
    let S : Stock.{u} := fun k g => ∃ b, ∃ h : b < a, earlier b h k g
    RingHull (Compose (fun k g => S k g ∨ Compose (Fresh S) k g))

def stage : Ordinal.{u} → Stock.{u} :=
  WellFounded.fix (C := fun _ => Stock.{u}) wellFounded_lt step

def fresh (a : Ordinal.{u}) := Fresh (previous stage a)

theorem at_zero (n) (f : Op.{u} n) : stage 0 n f ↔ Poly n f := by
  rw [stage,WellFounded.fix_eq,step,if_pos rfl]

theorem positive (a : Ordinal.{u}) (h : 0 < a) (n) (f : Op.{u} n) :
    stage a n f ↔ RingHull (Compose (stockAt stage fresh a)) n f := by
  conv => lhs; rw [stage,WellFounded.fix_eq,step,if_neg h.ne']
  have e : (fun k (g : Op.{u} k) => ∃ b, ∃ _ : b < a, stage b k g) = previous stage a := by
    funext k g
    exact propext ⟨fun ⟨b,h,t⟩ => ⟨b,h,t⟩,fun ⟨b,h,t⟩ => ⟨b,h,t⟩⟩
  change RingHull (Compose (fun k g =>
    (∃ b, ∃ _ : b < a, stage b k g) ∨
    Compose (Fresh (fun k g => ∃ b, ∃ _ : b < a, stage b k g)) k g)) n f ↔ _
  conv => rhs; unfold stockAt fresh; rw [← e]

theorem realize_fresh (a : Ordinal.{u}) (h : 0 < a) (n) (f : Op.{u} n)
    (p : fresh a n f) : CanonicalStep (previous stage a) f := by
  obtain ⟨I,ar,G,ops,T,t⟩ := p
  apply Compile.canonical_step _ ops T t
  exact fun c => ⟨0,h,(at_zero _ _).mpr (.const c)⟩

def hierarchy : Hierarchy.{u} := ofStages stage fresh at_zero positive realize_fresh

def ExistsAt (f : Op.{u} n) := ∃ a, stage a n f

def least (f : Op.{u} n) := hierarchy.least f

theorem stage_iff (h : ExistsAt f) : stage a n f ↔ least f ≤ a :=
  hierarchy.stage_iff_least h

theorem at_least (h : ExistsAt f) : stage (least f) n f := (stage_iff h).mpr le_rfl

theorem witness (h : ExistsAt f) :
    ∃ p : Presentation f, grade p ≤ least f ∧ hierarchy.trace (least f) p :=
  hierarchy.least_witness h

theorem arithmetic (p : stage a n f) (q : stage a n g) :
    stage a n (fun x => f x + g x) ∧ stage a n (fun x => f x - g x) ∧
      stage a n (fun x => f x * g x) := by
  have close {h : Op.{u} n} (t : RingHull (Compose (stage a)) n h) : stage a n h :=
    hierarchy.hull_closed (fun _ _ u => u) t
  exact ⟨close (.add (.base (.base p)) (.base (.base q))),
    close (.sub (.base (.base p)) (.base (.base q))),
    close (.mul (.base (.base p)) (.base (.base q)))⟩

theorem arithmetic_generation (p : ExistsAt f) (q : ExistsAt g) :
    least (fun x => f x + g x) ≤ max (least f) (least g) ∧
    least (fun x => f x - g x) ≤ max (least f) (least g) ∧
    least (fun x => f x * g x) ≤ max (least f) (least g) := by
  obtain ⟨h,j,t⟩ := arithmetic ((stage_iff p).mpr (le_max_left (least f) (least g)))
    ((stage_iff q).mpr (le_max_right _ _))
  exact ⟨(stage_iff ⟨_,h⟩).mp h,(stage_iff ⟨_,j⟩).mp j,(stage_iff ⟨_,t⟩).mp t⟩

theorem subst_generation {outer : Op.{u} k} {v : Fin k → Op n}
    (p : ExistsAt outer) (q : ∀ i, ExistsAt (v i)) :
    least (fun x => outer (fun i => v i x)) ≤
      max (least outer) (⨆ i, least (v i)) := by
  have h : stage (max (least outer) (⨆ i, least (v i))) n (fun x => outer (fun i => v i x)) :=
    hierarchy.subst ((stage_iff p).mpr (le_max_left _ _))
      (fun i => (stage_iff (q i)).mpr (le_max_of_le_right (Ordinal.le_iSup (fun j => least (v j)) i)))
  exact (stage_iff ⟨_,h⟩).mp h

theorem comp_generation (outer : Op.{u} 1) (p : ExistsAt outer) (q : ExistsAt f) :
    least (fun x => outer (fun _ => f x)) ≤ max (least outer) (least f) := by
  have h : stage (max (least outer) (least f)) n (fun x => outer (fun _ => f x)) :=
    hierarchy.subst ((stage_iff p).mpr (le_max_left _ _)) (fun _ => (stage_iff q).mpr (le_max_right _ _))
  exact (stage_iff ⟨_,h⟩).mp h

theorem generated_stage (p : Compounds.Syntax.Generated f) : ExistsAt f := by
  induction p with
  | literal c => exact ⟨0,(at_zero _ _).mpr (.const c)⟩
  | coord i => exact ⟨0,(at_zero _ _).mpr (.coord i)⟩
  | @comp k n g v _ _ h t =>
    let a := max (least g) (⨆ i, least (v i))
    refine ⟨a,hierarchy.subst ((stage_iff h).mpr (le_max_left _ _)) ?_⟩
    exact fun i => (stage_iff (t i)).mpr (le_max_of_le_right (Ordinal.le_iSup (fun j => least (v j)) i))
  | @adj n f I ar G T _ p ih =>
    let a := (⨆ i, least (G i))
    refine ⟨succ a,(positive _ (succ_pos _) _ _).mpr (.base (.base (.inr (.base ?_))))⟩
    exact ⟨I,ar,G,fun i => ⟨least (G i),(Ordinal.le_iSup (fun j => least (G j)) i).trans_lt (lt_succ a),
      at_least (ih i)⟩,T,p⟩

variable {I : Type u} {ar : I → ℕ}

theorem family_bound (G : ∀ i, Op.{u} (ar i)) (p : ∀ i, ExistsAt (G i)) :
    ∃ m : Ordinal.{u}, ∀ i, Invariant (G i) m :=
  hierarchy.hierarchy_bound Facts.fieldTrees G p

theorem rank_bound (G : I → Surreal.{u} → Surreal.{u}) (p : ∀ i, ExistsAt (liftOne (G i))) :
    ∃ m : Ordinal.{u}, ∀ i, VR (G i) ≤ BVR (G i) ∧ BVR (G i) ≤ ↑m :=
  hierarchy.hierarchy_ranks Facts.fieldTrees G p

end Dissertation.Phase2.Signs.Generation
