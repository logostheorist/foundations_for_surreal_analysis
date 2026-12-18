import SurrealAnalysis.Transfer.P2MarkedSpan

/-! The finite system in Proposition N is existential in a relational
presentation of ordered fields. Total inverse has its field interpretation.
The mark and the step function do not occur in the transfer language. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language
open scoped Classical

def fieldGraph : Language := ⟨fun _ => Empty,fun n => Atom (Fin n) × Fin n⟩

instance fieldModel (F : Type*) [LinearOrderedField F] : fieldGraph.Structure F where
  funMap s := Empty.elim s
  RelMap r x := Atom.holds x (x r.2) r.1

variable {K : Type u} {F : Type v} [LinearOrderedField F]

def rowGraph (a : Atom (Fin 3)) (x y z : Unit ⊕ K) : fieldGraph.Formula (Unit ⊕ K) :=
  let r : fieldGraph.Relations 3 := (a,0)
  r.formula ![.var x,.var y,.var z]

def graphAtom : Atom K → fieldGraph.Formula (Unit ⊕ K)
  | .nat x n => rowGraph (.nat 0 n) (.inr x) (.inr x) (.inr x)
  | .plus x y z => rowGraph (.plus 0 1 2) (.inr x) (.inr y) (.inr z)
  | .neg x y => rowGraph (.neg 0 1) (.inr x) (.inr y) (.inr y)
  | .times x y z => rowGraph (.times 0 1 2) (.inr x) (.inr y) (.inr z)
  | .inv x y => rowGraph (.inv 0 1) (.inr x) (.inr y) (.inr y)
  | .lt x y => rowGraph (.lt 0 1) (.inr x) (.inr y) (.inr y)
  | .large x => rowGraph (.large 1) (.inl ()) (.inr x) (.inr x)

theorem graph_atom (a : Atom K) (t : F) (p : K → F) :
    (graphAtom a).Realize (Sum.elim (fun _ => t) p) ↔ Atom.holds p t a := by
  cases a <;> unfold graphAtom rowGraph <;> rw [Formula.realize_rel] <;> rfl

def graphSystem (S : Finset (Atom K)) : fieldGraph.Formula (Unit ⊕ K) :=
  BoundedFormula.iInf S graphAtom

theorem graph_system (S : Finset (Atom K)) (t : F) (p : K → F) :
    (graphSystem S).Realize (Sum.elim (fun _ => t) p) ↔ System S p t := by
  rw [graphSystem,Formula.Realize,BoundedFormula.realize_iInf]
  exact forall_congr' fun a => forall_congr' fun _ => graph_atom a t p

def slotsFor (φ : fieldGraph.Formula (Unit ⊕ K)) :
    Unit ⊕ K → Unit ⊕ ↥φ.freeVarFinset
  | .inl _ => .inl ()
  | .inr x => if h : Sum.inr x ∈ φ.freeVarFinset then .inr ⟨.inr x,h⟩ else .inl ()

def projected (S : Finset (Atom K)) : fieldGraph.Formula Unit :=
  (graphSystem S).iExs (slotsFor (graphSystem S))

theorem projected_iff (S : Finset (Atom K)) (t : F) :
    (projected S).Realize (fun _ => t) ↔ ∃ p, System S p t := by
  rw [projected,Formula.realize_iExs]
  constructor
  · rintro ⟨v,h⟩
    let f := fun a => Sum.elim (fun _ : Unit => t) v (slotsFor (graphSystem S) a)
    refine ⟨fun x => f (.inr x),(graph_system _ _ _).mp ?_⟩
    have e : Sum.elim (fun _ : Unit => t) (fun x => f (.inr x)) = f := by
      funext a
      cases a <;> rfl
    rwa [e]
  rintro ⟨p,q⟩
  let φ := graphSystem S
  let g := Sum.elim (fun _ : Unit => t) p
  let v := fun a : φ.freeVarFinset => g a.val
  let f := fun a => Sum.elim (fun _ : Unit => t) v (slotsFor φ a)
  have e : (fun x : φ.freeVarFinset => f x.val) = fun x => g x.val := by
    funext x
    rcases x with ⟨(_|x),m⟩
    · rfl
    simp only [f,slotsFor,dif_pos m,Sum.elim_inr,v]
  refine ⟨v,?_⟩
  change φ.Realize f
  have a : φ.Realize g := (graph_system S t p).mpr q
  unfold Formula.Realize at *
  rw [← BoundedFormula.realize_restrictFreeVar Set.Subset.rfl]
  rw [← BoundedFormula.realize_restrictFreeVar Set.Subset.rfl] at a
  exact (iff_of_eq (congrArg (fun w =>
    (φ.restrictFreeVar (Set.inclusion Set.Subset.rfl)).Realize w default) e)).mpr a

theorem field_transfer (j : ℝ ↪ₑ[fieldGraph] base.{u}) (e : ∀ t, j t = inc t) :
    FieldTransfer.{u} := by
  intro S t h
  apply (projected_iff S t).mp
  rw [← j.map_formula]
  simpa only [Function.comp_def,e] using (projected_iff S (inc t)).mpr h

end Dissertation.Phase2.Witness.Naturals
