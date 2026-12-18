import SurrealAnalysis.Witnesses.P2WitnessGraphs
import SurrealAnalysis.Transfer.P2WitnessDelay

/-! Addendum 10. An explicit common language and coherent models on
the epsilon trees. The witness sentence belongs to the true fragment
of the smaller tree and fails on the larger tree. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Delay
open FirstOrder FirstOrder.Language Dissertation.B060
variable {L : Language.{v,w}} {B : Type*} [L.Structure B]

def constant (z : L.Functions 0) : B := Structure.funMap z (fun i => Fin.elim0 i)

def assertion (z : L.Functions 0) (g : L.Functions 1) : Matrix L :=
  let zero : L.Term (Fin 1 ⊕ Fin 1) := .func z (fun i => Fin.elim0 i)
  ⟨1,1,Term.equal (.var (.inr 0)) zero ⊓
    Term.equal (.func g (fun _ => .var (.inl 0))) zero⟩

theorem assertion_qf (z : L.Functions 0) (g : L.Functions 1) :
    (assertion z g).formula.IsQF :=
  BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
    (BoundedFormula.IsAtomic.equal _ _).isQF

theorem assertion_iff (z : L.Functions 0) (g : L.Functions 1) (x y : Fin 1 → B) :
    Sat (assertion z g) x y ↔ y 0 = constant z ∧ app g (x 0) = constant z := by
  unfold Sat assertion
  simp only [Formula.realize_inf,Formula.realize_equal,Term.realize_func,Term.realize_var,
    Sum.elim_inl,Sum.elim_inr,constant,app]
  rw [Subsingleton.elim (α := Fin 0 → B)
    (fun i : Fin 0 => Term.realize (Sum.elim x y) (L := L) (Fin.elim0 i))
    (fun i => Fin.elim0 i)]

theorem truth_iff (z : L.Functions 0) (g : L.Functions 1) :
    B ⊨ sentence (assertion z g) ↔ ∀ x : B, app g x = constant z := by
  rw [sentence_iff]
  constructor
  · intro h x
    obtain ⟨y,k⟩ := h (fun _ => x)
    exact ((assertion_iff _ _ _ _).mp k).2
  · intro h x
    exact ⟨fun _ => constant z,(assertion_iff _ _ _ _).mpr ⟨rfl,h _⟩⟩

inductive Symbol : ℕ → Type
  | z : Symbol 0
  | e : Symbol 0
  | d : Symbol 1

def lang (_E : Ordinal.{u}) : Language := ⟨Symbol,fun _ => Empty⟩

def z (E : Ordinal.{u}) : (lang E).Functions 0 := Symbol.z
def e (E : Ordinal.{u}) : (lang E).Functions 0 := Symbol.e
def d (E : Ordinal.{u}) : (lang E).Functions 1 := Symbol.d

def treeZero (γ : Ordinal.{u}) : Tree (eps γ) := ⟨0,by
  rw [length_zero]; exact phi_pos zero_lt_one _⟩
def treeOne (γ : Ordinal.{u}) : Tree (eps γ) := ⟨1,by
  rw [← Dissertation.SurdReview.emb_unit,length_ordinal]; exact one_lt_phi zero_lt_one _⟩

def treeOp (E γ : Ordinal.{u}) :
    ∀ {n}, Symbol n → (Fin n → Tree (eps γ)) → Tree (eps γ)
  | _,.z,_ => treeZero γ
  | _,.e,_ => treeOne γ
  | _,.d,x => ⟨D E (x 0).val,output E γ _⟩

instance stage (E γ : Ordinal.{u}) : (lang E).Structure (Tree (eps γ)) where
  funMap := treeOp E γ
  RelMap r := Empty.elim r

def globalOp (E : Ordinal.{u}) : ∀ {n}, Symbol n → (Fin n → Surreal.{u}) → Surreal.{u}
  | _,.z,_ => 0
  | _,.e,_ => 1
  | _,.d,x => D E (x 0)

instance full (E : Ordinal.{u}) : (lang E).Structure Surreal.{u} where
  funMap := globalOp E
  RelMap r := Empty.elim r

variable {γ δ : Ordinal.{u}}

def inclusion (E : Ordinal.{u}) (h : γ ≤ δ) :
    Tree (eps γ) ↪[lang E] Tree (eps δ) where
  toFun x := ⟨x.val,x.property.trans_le ((phi_normal 1).monotone h)⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun a : Tree (eps δ) => a.val) e)
  map_fun' := by
    intro n g x
    change Symbol n at g
    cases g <;> exact Subtype.ext rfl
  map_rel' := fun r => Empty.elim r

theorem tree_truth (γ : Ordinal.{u}) :
    Tree (eps γ) ⊨ sentence (assertion (z (eps γ)) (d (eps γ))) := by
  rw [truth_iff]
  exact fun x => Subtype.ext (off (eps_limit γ) x.property)

theorem true_fragment (γ : Ordinal.{u}) :
    sentence (assertion (z (eps γ)) (d (eps γ))) ∈ trueFragment (lang (eps γ)) (Tree (eps γ)) :=
  ⟨⟨_,assertion_qf _ _,rfl⟩,tree_truth γ⟩

def boundary (h : γ < δ) : Tree (eps δ) :=
  ⟨Ordinal.toSurreal (eps γ),by rw [length_ordinal]; exact (phi_normal 1).strictMono h⟩

theorem larger_false (h : γ < δ) :
    ¬Tree (eps δ) ⊨ sentence (assertion (z (eps γ)) (d (eps γ))) := by
  rw [truth_iff]
  intro k
  have p : D (eps γ) (Ordinal.toSurreal (eps γ)) = 0 :=
    congrArg Subtype.val (k (boundary h))
  exact one_ne_zero ((at_boundary _).symm.trans p)

theorem full_false (E : Ordinal.{u}) :
    ¬Surreal.{u} ⊨ sentence (assertion (z E) (d E)) := by
  rw [truth_iff]
  exact fun k => one_ne_zero ((at_boundary E).symm.trans (k (Ordinal.toSurreal E)))

theorem failed_transfer (h : γ < δ) :
    ¬Tree (eps δ) ⊨ trueFragment (lang (eps γ)) (Tree (eps γ)) := by
  intro q
  exact larger_false h ((Theory.model_iff _).mp q _ (true_fragment γ))

theorem not_elementary (h : γ < δ) : ¬Elementary (inclusion (eps γ) h.le) := by
  rintro ⟨g,_⟩
  exact larger_false h ((g.map_sentence _).mp (tree_truth γ))

theorem actual_witness (h : γ < δ) :
    ∃ p : ∃ y, Sat (column (d (eps γ))) (fun _ => treeOne δ) y,
      least birthday (column (d (eps γ))) (fun _ => treeOne δ) p = eps γ := by
  have pr : app (d (eps γ)) (boundary h) = treeOne δ := Subtype.ext (at_boundary (eps γ))
  have p : ∃ y, Sat (column (d (eps γ))) (fun _ => treeOne δ) y :=
    ⟨fun _ => boundary h,(column_iff _ _ _).mpr pr⟩
  refine ⟨p,?_⟩
  have l := column_height birthday (d (eps γ)) (fun _ => treeOne δ) p
  refine l.unique ?_
  refine ⟨⟨boundary h,pr,length_ordinal _⟩,?_⟩
  rintro _ ⟨y,q,rfl⟩
  exact le_of_not_gt fun w => zero_ne_one
    ((off (eps_limit γ) w).symm.trans (congrArg Subtype.val q))

end Dissertation.Phase2.Witness.Delay
