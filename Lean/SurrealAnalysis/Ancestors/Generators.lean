import SurrealAnalysis.Uniformity.Coordinates
import SurrealAnalysis.Majorants.Equality

/-! B060. A chosen dependency relation, its closure under finite paths,
and finite terms over a jointly interpreted, arity-indexed family. -/
noncomputable section
universe u v
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060

section Paths
variable {J : Type v} (dep : J → J → Prop) (roots : Set J)

/-- dep j i means that i actually uses j. -/
def layer : ℕ → Set J
  | 0 => roots
  | n+1 => {j | ∃ i ∈ layer n, dep j i}

def ancestors := {j | ∃ n : ℕ, j ∈ layer dep roots n}

theorem root_mem {i} (h : i ∈ roots) : i ∈ ancestors dep roots := ⟨0,h⟩

theorem child_mem {i j} (h : i ∈ ancestors dep roots) (d : dep j i) :
    j ∈ ancestors dep roots := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,i,hn,d⟩

theorem ancestors_least (S : Set J) (r : roots ⊆ S)
    (c : ∀ i ∈ S, ∀ j, dep j i → j ∈ S) : ancestors dep roots ⊆ S := by
  rintro j ⟨n,h⟩
  induction n generalizing j with
  | zero => exact r h
  | succ n ih =>
    obtain ⟨i,hi,d⟩ := h
    exact c i (ih hi) j d

/-- Even if J is large, each layer and the union are small for small
roots and small direct dependency lists. -/
theorem ancestors_small (r : Small.{u} roots) (c : ∀ i, Small.{u} {j // dep j i}) :
    Small.{u} (ancestors dep roots) := by
  have all (n) : Small.{u} (layer dep roots n) := by
    induction n with
    | zero => exact r
    | succ n ih =>
      let f : (Σ i : layer dep roots n, {j // dep j i.val}) → layer dep roots (n+1) :=
        fun p => ⟨p.2.val,p.1.val,p.1.property,p.2.property⟩
      apply small_of_surjective (f := f)
      rintro ⟨j,i,hi,d⟩
      exact ⟨⟨⟨i,hi⟩,j,d⟩,rfl⟩
  let g : (Σ n : ℕ, layer dep roots n) → ancestors dep roots :=
    fun p => ⟨p.2.val,p.1,p.2.property⟩
  apply small_of_surjective (f := g)
  rintro ⟨j,n,h⟩
  exact ⟨⟨n,j,h⟩,rfl⟩
end Paths

variable {I : Type u} {arity : I → ℕ} {n : ℕ}

def TreeMap (f : Inputs.{u} n → Surreal.{u}) (T : Ordinal.{u}) :=
  ∀ x, (∀ i, length (x i) < T) → length (f x) < T

def Invariant (f : Inputs.{u} n → Surreal.{u}) (m : Ordinal.{u}) :=
  ∀ g, TreeMap f (phi (m+1) g)

theorem invariant_up {f : Inputs.{u} n → Surreal.{u}} {m k : Ordinal.{u}}
    (h : Invariant f m) (le : m ≤ k) : Invariant f k := by
  rcases le.eq_or_lt with rfl|lt
  · exact h
  intro g
  have e : m+1 < k+1 := Order.succ_lt_succ lt
  simpa only [phi_fixed e] using h (phi (k+1) g)

theorem index_bound (a : Ordinal.{u}) : a ≤ phi a 0 := by
  induction a using Ordinal.induction with
  | h a ih =>
    by_contra! l
    have s := (phi_normal (phi a 0)).strictMono (phi_pos ((Ordinal.zero_le _).trans_lt l) 0)
    rw [phi_fixed l] at s
    exact s.not_le (ih _ l)

theorem constant_level (c : Surreal.{u}) :
    Invariant (fun _ : Inputs n => c) (length c) := by
  intro g _ _
  exact (Order.lt_succ _).trans_le ((index_bound _).trans
    ((phi_normal _).monotone (Ordinal.zero_le g)))

/-- The generator index supplies all constants other than zero and one.
The quotient rule records definedness at every input. -/
inductive Built (G : ∀ i, Inputs.{u} (arity i) → Surreal.{u}) :
    (Inputs.{u} n → Surreal.{u}) → Prop
  | coord (i : Fin n) : Built G (fun x => x i)
  | zero : Built G (fun _ => 0)
  | one : Built G (fun _ => 1)
  | apply (i : I) (a : Fin (arity i) → Inputs.{u} n → Surreal.{u}) :
      (∀ j, Built G (a j)) → Built G (fun x => G i (fun j => a j x))
  | add {a b} : Built G a → Built G b → Built G (fun x => a x + b x)
  | sub {a b} : Built G a → Built G b → Built G (fun x => a x - b x)
  | mul {a b} : Built G a → Built G b → Built G (fun x => a x * b x)
  | div {a b z} : Built G a → Built G b → (∀ x, b x ≠ 0) →
      (∀ x, z x * b x = a x) → Built G z

def FieldTrees.{w} := ∀ a g : Ordinal.{w}, FieldBounds (phi (a+1) g)

theorem built_closed {G : ∀ i, Inputs.{u} (arity i) → Surreal.{u}}
    {f : Inputs.{u} n → Surreal.{u}} {m : Ordinal.{u}} (field : FieldTrees.{u})
    (children : ∀ i, Invariant (G i) m) (t : Built G f) : Invariant f m := by
  intro g x hx
  have ht := height_fixed m g
  induction t with
  | coord i => exact hx i
  | zero => rw [length_zero]; exact phi_pos (Ordinal.succ_pos m) g
  | one =>
    rw [← emb_unit, length_ordinal]
    exact one_lt_phi (Ordinal.succ_pos m) g
  | apply i a _ h => exact children i g _ h
  | add _ _ ha hb => exact (length_add_le _ _).trans_lt (nadd_lt_omega_fixed ht ha hb)
  | sub _ _ ha hb => exact sub_closed ht ha hb
  | mul _ _ ha hb => exact (field m g).mul ha hb
  | div _ _ nz eq ha hb => exact (field m g).div ha hb (nz x) (eq x)


theorem built_substitution {G : ∀ i, Inputs.{u} (arity i) → Surreal.{u}}
    {m : ℕ} {f : Inputs.{u} n → Surreal.{u}} (t : Built G f)
    (a : Fin n → Inputs.{u} m → Surreal.{u}) (ha : ∀ j, Built G (a j)) :
    Built G (fun x => f (fun j => a j x)) := by
  induction t with
  | coord i => exact ha i
  | zero => exact .zero
  | one => exact .one
  | apply i b _ h => exact .apply i (fun j x => b j (fun k => a k x)) h
  | add _ _ ha hb => exact .add ha hb
  | sub _ _ ha hb => exact .sub ha hb
  | mul _ _ ha hb => exact .mul ha hb
  | div _ _ nz eq ha hb => exact .div ha hb (fun _ => nz _) (fun _ => eq _)

section Unary
variable (F : I → Surreal.{u} → Surreal.{u})

def liftOne (f : Surreal.{u} → Surreal.{u}) (x : Inputs.{u} 1) := f (x 0)

def Generated (f : Surreal.{u} → Surreal.{u}) :=
  Built (arity := fun _ : I => 1) (fun i => liftOne (F i)) (liftOne f)

theorem include_generator (i : I) : Generated F (F i) :=
  Built.apply i (fun j x => x j) Built.coord

theorem lift_bound (f : Surreal.{u} → Surreal.{u}) (m : Ordinal.{u}) :
    Invariant (liftOne f) m ↔ BVR f ≤ ↑m := by
  rw [uniform_iff]
  exact ⟨fun h g x hx => h g (fun _ => x) (fun _ => hx),fun h g x hx => h g _ (hx 0)⟩

def familyRank (R : (Surreal.{u} → Surreal.{u}) → WithTop Ordinal.{u}) :=
  ⨆ f : {f // Generated F f}, R f.val

theorem generator_lower (R : (Surreal.{u} → Surreal.{u}) → WithTop Ordinal.{u}) :
    (⨆ i, R (F i)) ≤ familyRank F R :=
  iSup_le (fun i => le_iSup (fun f : {f // Generated F f} => R f.val)
    ⟨F i,include_generator F i⟩)

theorem family_bvr (field : FieldTrees.{u}) :
    familyRank F BVR = ⨆ i, BVR (F i) := by
  refine le_antisymm ?_ (generator_lower F _)
  cases h : (⨆ i, BVR (F i)) with
  | top => exact le_top
  | coe m =>
    refine iSup_le fun f => (lift_bound _ _).mp (built_closed field ?_ f.property)
    intro i
    exact (lift_bound _ _).mpr ((le_iSup (fun j => BVR (F j)) i).trans_eq h)

theorem family_vr (field : FieldTrees.{u}) {m : Ordinal.{u}} (h : (⨆ i, VR (F i)) = ↑m) :
    ↑m ≤ familyRank F VR ∧ familyRank F VR ≤ ↑(m+1) := by
  refine ⟨h.ge.trans (generator_lower F _),?_⟩
  have l : familyRank F VR ≤ familyRank F BVR :=
    iSup_mono (fun f => (bridge f.val).1)
  rw [family_bvr F field] at l
  apply l.trans
  refine iSup_le fun i => ?_
  rw [WithTop.coe_add,WithTop.coe_one]
  exact (bridge _).2.trans (add_le_add_right ((le_iSup (fun j => VR (F j)) i).trans_eq h) _)

theorem family_zero (field : FieldTrees.{u}) (h : (⨆ i, VR (F i)) = ↑(0 : Ordinal.{u})) :
    familyRank F VR = ↑(0 : Ordinal.{u}) := by
  refine le_antisymm ?_ (family_vr F field h).1
  have l : familyRank F VR ≤ familyRank F BVR :=
    iSup_mono (fun f => (bridge f.val).1)
  rw [family_bvr F field] at l
  refine l.trans (iSup_le fun i => (uniform_iff _ _).mpr ?_)
  intro g x hx
  have b := bound_of_vr_le ((le_iSup (fun j => VR (F j)) i).trans_eq h)
  exact length_lt_of_rho_lt (height_fixed _ _) (b g x (by simpa only [zero_add] using hx))
end Unary

end Dissertation.SurdReview
