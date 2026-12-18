import SurrealAnalysis.Atomic.P2AtomicConcrete
import SurrealAnalysis.NormalForms.P2Summable
import SurrealAnalysis.NormalForms.P2Ressayre

/-! §6.7. Paths use actual terms, not just monomials. A function on the
log-atomic subtype is represented by any extension, tested only there. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open NormalForm Cuesta Compounds.Exponential Signs.Atomic
open Dissertation.B045 Dissertation.SurdReview
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue
variable {x y : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}

def ell (x : Surreal.{u}) := logValue (omegaMap (ind x))

theorem ell_eq (p : Truncations.ExpData candidate.{u}) (h : x ≠ 0) :
    ell x = p.ell x h := by
  unfold ell Truncations.ExpData.ell
  rw [← p.shift_exp,log_exp]

def Pre (d : Surreal.{u} → Surreal.{u}) : Prop :=
  (∀ a, Atom a → ∃ r : ℝ, 0 < r ∧ ∃ b, d a = real r * omegaMap b) ∧
  (∀ a b, Atom a → Atom b → ¬ Dom (max a b) (logValue (d a) - logValue (d b))) ∧
  ∀ a, Atom a → Atom (candidate a) ∧ d (candidate a) = candidate a * d a

structure Derivation (D : Surreal.{u} → Surreal.{u}) : Prop where
  leibniz : ∀ a b, D (a*b) = a * D b + b * D a
  strong : ∀ (I : Type u) (f : I → Surreal.{u}) (h : Summation.Summable f),
    Summation.Summable (D ∘ f) ∧ Summation.IsSum (D ∘ f) (D (Summation.total h))
  compatible : ∀ a, D (candidate a) = candidate a * D a
  kernel : ∀ a, D a = 0 ↔ a ∈ Set.range real
  positive : ∀ a, Large a → 0 < D a

def Branch (x : Surreal.{u}) := {p : ℕ → Surreal.{u} // p 0 ∈ terms x ∧ ∀ i, p (i+1) ∈ terms (ell (p i))}

def choices (x : Surreal.{u}) : ℕ → Set Surreal.{u}
  | 0 => terms x
  | i+1 => ⋃ a : choices x i, terms (ell a)

theorem terms_small (x : Surreal.{u}) : Small.{u} (terms x) := by
  haveI := Scale.small_support x
  exact small_range _

theorem choices_small (x : Surreal.{u}) (i : ℕ) : Small.{u} (choices x i) := by
  induction i with
  | zero => exact terms_small _
  | succ i ih =>
    haveI : ∀ a : choices x i, Small.{u} (terms (ell a)) := fun _ => terms_small _
    rw [choices]
    exact small_iUnion _

theorem choice_mem (p : Branch x) (i : ℕ) : p.val i ∈ choices x i := by
  induction i with
  | zero => exact p.property.1
  | succ i ih =>
    rw [choices]
    exact Set.mem_iUnion.mpr ⟨⟨_,ih⟩,p.property.2 i⟩

instance path_small (x : Surreal.{u}) : Small.{u} (Branch x) := by
  haveI := choices_small x
  let code : Branch x → ∀ i, choices x i := fun p i => ⟨_,choice_mem p i⟩
  apply small_of_injective (f := code)
  exact fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

theorem term_ne (t : y ∈ terms x) : y ≠ 0 := by
  obtain ⟨e,rfl⟩ := t
  exact e.property

theorem mono_term (a : Surreal.{u}) : terms (omegaMap a) = {omegaMap a} := by
  obtain ⟨e,rfl⟩ := Dissertation.B047.onto a
  rw [scale_value]
  ext y
  constructor
  · rintro ⟨⟨b,t⟩,rfl⟩
    have k := (b.nonzero_iff).mpr t
    rw [coeff_of_scale] at k
    have h := Scale.ext_val (show e.val = b.val from by
      by_contra n
      exact k (if_neg n))
    subst b
    exact Scale.self_term e
  intro t
  exact ⟨⟨e,show Scale.term e.val e ≠ 0 by rw [Scale.self_term]; exact e.pos.ne'⟩,
    (Scale.self_term e).trans (show y = e.val from t).symm⟩

theorem atomic_term (p : Atom x) : terms x = {x} := by
  obtain ⟨a,t⟩ := p.2 0
  change x = omegaMap a at t
  rw [t,mono_term]

theorem atomic_ell (p : Atom x) : ell x = logValue x := by
  obtain ⟨a,t⟩ := p.2 0
  change x = omegaMap a at t
  rw [t,ell,ind_omega]

theorem atomic_log (p : Atom x) : Atom (logValue x) :=
  ⟨Concrete.down p.1 1,fun n => by rw [← Function.iterate_succ_apply]; exact p.2 (n+1)⟩

theorem follows (p : Branch x) (i : ℕ) (t : Atom (p.val i)) :
    p.val (i+1) = logValue (p.val i) := by
  have k := p.property.2 i
  rw [atomic_ell t,atomic_term (atomic_log t)] at k
  exact k

def contribution (d : Surreal.{u} → Surreal.{u}) (p : Branch x) (i : ℕ) :=
  (∏ j ∈ Finset.range i, p.val j) * d (p.val i)

theorem persistent (h : Pre d) (p : Branch x) {i j : ℕ} (t : Atom (p.val i)) (l : i ≤ j) :
    Atom (p.val j) ∧ contribution d p j = contribution d p i := by
  induction j, l using Nat.le_induction with
  | base => exact ⟨t,rfl⟩
  | succ j _ ih =>
    have a : Atom (p.val (j+1)) := by rw [follows p j ih.1]; exact atomic_log ih.1
    have b := (h.2.2 _ a).2
    have e : candidate (p.val (j+1)) = p.val j := by
      rw [follows p j ih.1,exp_log onto ih.1.1.pos]
    rw [e] at b
    refine ⟨a,Eq.trans ?_ ih.2⟩
    rw [contribution,Finset.prod_range_succ,mul_assoc,← b,contribution]

def value (d : Surreal.{u} → Surreal.{u}) (p : Branch x) :=
  if h : ∃ i, Atom (p.val i) then contribution d p h.choose else 0

theorem at_hit (h : Pre d) (p : Branch x) (i : ℕ) (t : Atom (p.val i)) :
    value d p = contribution d p i := by
  have e : ∃ j, Atom (p.val j) := ⟨i,t⟩
  rw [value,dif_pos e]
  rcases le_total i e.choose with l|l
  · exact (persistent h p t l).2
  exact (persistent h p e.choose_spec l).2.symm

theorem never (d : Surreal.{u} → Surreal.{u}) (p : Branch x) (h : ∀ i, ¬ Atom (p.val i)) :
    value d p = 0 := dif_neg (not_exists.mpr h)

theorem iterate_atom (a : Atom x) (i : ℕ) : Atom (logValue^[i] x) := by
  induction i with
  | zero => exact a
  | succ i ih => rw [Function.iterate_succ_apply']; exact atomic_log ih

def canonicalPath (a : Atom x) : Branch x := by
  refine ⟨fun i => logValue^[i] x,?_,?_⟩
  · rw [atomic_term a]; exact rfl
  intro i
  dsimp only
  rw [atomic_ell (iterate_atom a i),Function.iterate_succ_apply',
    atomic_term (atomic_log (iterate_atom a i))]
  exact rfl

theorem onlyPath (a : Atom x) (p : Branch x) : p = canonicalPath a := by
  apply Subtype.ext
  funext i
  change p.val i = logValue^[i] x
  induction i with
  | zero =>
    have t := p.property.1
    exact (Set.mem_singleton_iff.mp ((Set.ext_iff.mp (atomic_term a) _).mp t))
  | succ i ih =>
    have t : Atom (p.val i) := ih.symm ▸ iterate_atom a i
    rw [follows p i t,ih,Function.iterate_succ_apply']

theorem atom_value (h : Pre d) (a : Atom x) (p : Branch x) : value d p = d x := by
  have t : p.val 0 = x := by rw [onlyPath a p]; rfl
  rw [at_hit h p 0 (t.symm ▸ a),contribution,t]
  simp

theorem atom_sum (h : Pre d) (a : Atom x) :
    Summation.Summable (value d (x := x)) ∧ Summation.IsSum (value d (x := x)) (d x) := by
  haveI : Subsingleton (Branch x) :=
    ⟨fun p q => (onlyPath a p).trans (onlyPath a q).symm⟩
  constructor
  · constructor
    · have t : Summation.unionSupport (value d (x := x)) = Scale.active (d x) := by
        ext e
        rw [Summation.mem_union,← e.nonzero_iff]
        exact ⟨fun ⟨p,k⟩ => by rwa [atom_value h a p] at k,
          fun k => ⟨canonicalPath a,by rwa [atom_value h a]⟩⟩
      rw [t]
      exact (InvImage.wf (fun z : Scale.active (d x) =>
        (Dissertation.B047.supportScan (d x)).before z.val) Ordinal.lt_wf).mono
          (fun b _ l => (Dissertation.B047.supportScan _).step _ _ b.property l)
    intro e
    exact Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)
  apply Summation.isSum_iff.mpr
  funext e
  rw [Summation.sumCoeff,finsum_eq_single _ (canonicalPath a)
    (fun p n => (n (onlyPath a p)).elim),atom_value h a]

theorem extension (h : Pre d) (a : Atom x) :
    Summation.total (atom_sum h a).1 = d x :=
  (Summation.sum_unique (atom_sum h a).1).unique (Summation.total_spec _) (atom_sum h a).2

end Dissertation.Phase2.Paths
