import SurrealAnalysis.Theories.P2WitnessFragment

/-! Depth-indexed witness reflection. Bounded formulas with no free
variables and n outer slots encode n parameters. Reflection at
depth d is equivalent to agreement through d+1. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]
  {b : B → Ordinal.{u}} {U T : Ordinal.{u}} {f : A ↪[L] B} {d n : ℕ}

def depth : {n : ℕ} → L.BoundedFormula Empty n → ℕ
  | _,.falsum => 0
  | _,.equal _ _ => 0
  | _,.rel _ _ => 0
  | _,.imp p q => max (depth p) (depth q)
  | _,.all p => depth p + 1

theorem depth_not (φ : L.BoundedFormula Empty n) : depth φ.not = depth φ := by
  simp [BoundedFormula.not,depth]

theorem depth_ex (φ : L.BoundedFormula Empty (n+1)) : depth φ.ex = depth φ + 1 := by
  rw [BoundedFormula.ex,depth_not,depth,depth_not]

theorem depth_zero {φ : L.BoundedFormula Empty n} : depth φ = 0 ↔ φ.IsQF := by
  constructor
  · induction φ with
    | falsum => exact fun _ => .falsum
    | equal a b => exact fun _ => (BoundedFormula.IsAtomic.equal a b).isQF
    | rel r ts => exact fun _ => (BoundedFormula.IsAtomic.rel r ts).isQF
    | imp p q hp hq =>
      intro h
      have a := max_le_iff.mp (show max (depth p) (depth q) ≤ 0 from h.le)
      exact .imp (hp (Nat.eq_zero_of_le_zero a.1)) (hq (Nat.eq_zero_of_le_zero a.2))
    | all _ _ => simp [depth]
  · intro h
    induction h with
    | falsum => rfl
    | of_isAtomic h => cases h <;> rfl
    | imp _ _ a b => rw [depth,a,b,max_self]

def through (d : ℕ) : Set (Matrix L) :=
  {m | ∃ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)), depth φ ≤ d ∧ m = singleMatrix φ}

def agreement (f : A ↪[L] B) (d : ℕ) :=
  ∀ n (φ : L.BoundedFormula Empty n), depth φ ≤ d →
    ∀ x : Fin n → A, φ.Realize default (f ∘ x) ↔ φ.Realize default x

theorem depth_step (c : Ceiling b U) (t : 0 < T) (whole : Whole f b T) :
    profile b (through (L := L) d) T ≤ T ↔ agreement f (d+1) := by
  rw [reflect_iff c t whole]
  constructor
  · intro h n φ
    induction φ with
    | falsum => exact fun _ _ => Iff.rfl
    | equal a b =>
      intro _ x
      have q := atomic_agreement f (BoundedFormula.IsAtomic.equal a b) default x
      rw [Unique.eq_default (f ∘ (default : Empty → A))] at q
      exact q
    | rel r ts =>
      intro _ x
      have q := atomic_agreement f (BoundedFormula.IsAtomic.rel r ts) default x
      rw [Unique.eq_default (f ∘ (default : Empty → A))] at q
      exact q
    | imp p q hp hq =>
      intro l x
      rw [depth,max_le_iff] at l
      rw [BoundedFormula.realize_imp,BoundedFormula.realize_imp,hp l.1,hq l.2]
    | @all n p ih =>
      intro l x
      rw [depth,Nat.succ_le_succ_iff] at l
      rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
      have eq (y : A) := ih (l.trans (Nat.le_succ _)) (Fin.snoc x y)
      simp only [Fin.comp_snoc] at eq
      constructor
      · exact fun a y => (eq y).mp (a _)
      · intro k y
        by_contra ny
        have z := h (singleMatrix p.not) ⟨n,p.not,by rwa [depth_not],rfl⟩ x
          ⟨fun _ => y,(single_sat _ _ _).mpr (BoundedFormula.realize_not.mpr ny)⟩
        obtain ⟨v,hv⟩ := z
        exact (BoundedFormula.realize_not.mp ((single_sat _ _ _).mp hv)) ((eq _).mpr (k _))
  · rintro a _ ⟨n,φ,l,rfl⟩ x ⟨y,p⟩
    let x' : Fin n → A := x
    have ex := (a _ φ.ex (by rw [depth_ex]; exact Nat.succ_le_succ l) x').mp
      (BoundedFormula.realize_ex.mpr ⟨y (0 : Fin 1),(single_sat _ _ _).mp p⟩)
    obtain ⟨v,hv⟩ := BoundedFormula.realize_ex.mp ex
    have eq := (a _ φ (l.trans (Nat.le_succ _)) (Fin.snoc x' v)).mpr hv
    rw [Fin.comp_snoc] at eq
    exact ⟨fun _ => v,(single_sat _ _ _).mpr eq⟩

theorem separate_witnesses :
    (∀ z : Bool, ∃ y : Bool, y = z) ∧ ¬∃ y : Bool, ∀ z : Bool, y = z := by
  refine ⟨fun z => ⟨z,rfl⟩,?_⟩
  rintro ⟨y,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

end Dissertation.Phase2.Witness
