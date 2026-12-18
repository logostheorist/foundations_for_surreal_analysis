import SurrealAnalysis.Theories.P2WitnessFragment

/-! Graph and column queries as first-order matrices. Chosen witness
names are external, and the minimum need not determine their values. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]
  {b : B → Ordinal.{u}} {U T : Ordinal.{u}}

def app (g : L.Functions 1) (x : B) := Structure.funMap g (fun _ => x)

def graph (g : L.Functions 1) : Matrix L :=
  ⟨1,1,Term.equal (.var (.inr 0)) (.func g fun _ => .var (.inl 0))⟩

def column (g : L.Functions 1) : Matrix L :=
  ⟨1,1,Term.equal (.func g fun _ => .var (.inr 0)) (.var (.inl 0))⟩

theorem graph_qf (g : L.Functions 1) : (graph g).formula.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem column_qf (g : L.Functions 1) : (column g).formula.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem graph_iff (g : L.Functions 1) (x y : Fin 1 → B) :
    Sat (graph g) x y ↔ y 0 = app g (x 0) := by
  simp [Sat,graph,Term.realize,app]

theorem column_iff (g : L.Functions 1) (x y : Fin 1 → B) :
    Sat (column g) x y ↔ app g (y 0) = x 0 := by
  simp [Sat,column,Term.realize,app]

theorem graph_exists (g : L.Functions 1) (x : Fin 1 → B) :
    ∃ y, Sat (graph g) x y := ⟨fun _ => app g (x 0),(graph_iff _ _ _).mpr rfl⟩

theorem graph_height (b : B → Ordinal.{u}) (g : L.Functions 1) (x : Fin 1 → B) :
    least b (graph g) x (graph_exists g x) = b (app g (x 0)) := by
  obtain ⟨y,h,e⟩ := (least_spec (b := b) (graph_exists g x)).1
  exact e.symm.trans ((tuple_one b y).trans (congrArg b ((graph_iff g x y).mp h)))

theorem column_height (b : B → Ordinal.{u}) (g : L.Functions 1) (x : Fin 1 → B)
    (h : ∃ y, Sat (column g) x y) :
    IsLeast {a | ∃ y, app g y = x 0 ∧ b y = a} (least b (column g) x h) := by
  obtain ⟨⟨y,q,e⟩,m⟩ := least_spec (b := b) h
  refine ⟨⟨_,(column_iff g x y).mp q,(tuple_one b y).symm.trans e⟩,?_⟩
  rintro _ ⟨z,l,rfl⟩
  exact m ⟨fun _ => z,(column_iff _ _ _).mpr l,tuple_one b _⟩

def missingColumn (g : L.Functions 1) : L.Formula (Fin 1) :=
  ((column g).formula.iExs id).not

theorem missing_iff (g : L.Functions 1) (x : B) :
    (missingColumn g).Realize (fun _ => x) ↔ ¬∃ y, app g y = x := by
  unfold missingColumn
  rw [Formula.realize_not,Formula.realize_iExs]
  apply not_congr
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_,(column_iff g (fun _ => x) y).mp h⟩
  · rintro ⟨y,h⟩
    exact ⟨fun _ => y,(column_iff g (fun _ => x) _).mpr h⟩

theorem rows_agree (f : A ↪[L] B) (g : L.Functions 1) (x y : A) :
    app g (f x) = f y ↔ app g x = y := by
  unfold app
  have a := f.map_fun g (fun _ => x)
  rw [show Structure.funMap g (fun _ => f x) = f _ from a.symm, f.injective.eq_iff]

theorem lost_column (f : A ↪[L] B) (g : L.Functions 1) (x : A)
    (h : ¬ ∃ y, app g y = x) (k : ∃ y, app g y = f x) :
    (missingColumn g).Realize (fun _ => x) ∧
    ¬ (missingColumn g).Realize (fun _ => f x) ∧ ¬Elementary f := by
  refine ⟨(missing_iff _ _).mpr h,mt (missing_iff _ _).mp (not_not.mpr k),?_⟩
  rintro ⟨e,a⟩
  have q := (e.map_formula (missingColumn g) fun _ => x).mpr ((missing_iff _ _).mpr h)
  have eq : e ∘ (fun _ : Fin 1 => x) = fun _ => f x := funext fun _ => a x
  rw [eq] at q
  exact (missing_iff _ _).mp q k

end Dissertation.Phase2.Witness
