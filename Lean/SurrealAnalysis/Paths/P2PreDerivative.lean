import SurrealAnalysis.Paths.P2LogBlocks
import SurrealAnalysis.Atomic.P2AtomicSpectrum

/-! The formula for the pre-derivation. Work coefficientwise on the
two families, so a common block cancels even at limit indices. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Signs.Atomic Signs.Atomic.Concrete Compounds.Exponential Cuesta NormalForm
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Scale (coeff)
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue
variable {x y : Surreal.{u}} {e : Scale.{u}}

theorem count_once {I : Type v} [Small.{u} I] {f : I → Surreal.{u}}
    (h : Summation.Summable f) (inj : Function.Injective f) (m : ∀ i, ∃ b, f i = omegaMap b)
    (e : Scale.{u}) :
    coeff (Summation.total h) e = if e.val ∈ Set.range f then 1 else 0 := by
  rw [(Summation.total_spec h).2,Summation.sumCoeff]
  split
  next p =>
    obtain ⟨i,t⟩ := p
    rw [finsum_eq_single _ i,t,coeff_of_scale,if_pos rfl]
    intro j ne
    exact not_ne_iff.mp fun k => ne (inj ((mono_support (m j) k).trans t.symm))
  next p =>
    exact finsum_eq_zero_of_forall_eq_zero fun i =>
      not_ne_iff.mp fun k => p ⟨i,mono_support (m i) k⟩

def inner (p : Atom x) := Summation.total (log_sum p)

theorem inner_coeff (p : Atom x) (e : Scale.{u}) :
    coeff (inner p) e = if e.val ∈ Set.range (logs x) then 1 else 0 :=
  count_once _ (fun _ _ h => Nat.succ.inj ((decreasing_logs p.1).injective h))
    (fun n => p.2 (n+1)) e

variable (k : ∀ a : Ordinal.{u}, Atom (base a))

def outer (p : Atom x) : Surreal.{u} := by
  haveI := index_small p.1
  haveI : Small.{u} ((indices x) ×ₗ ℕ) := small_of_injective ofLex.injective
  exact Summation.total (joint_sum k x)

theorem outer_coeff (p : Atom x) (e : Scale.{u}) :
    coeff (outer k p) e = if e.val ∈ Set.range (blocks x) then 1 else 0 := by
  haveI := index_small p.1
  haveI : Small.{u} ((indices x) ×ₗ ℕ) := small_of_injective ofLex.injective
  exact count_once (joint_sum k x) (block_order x).injective
    (fun i => (k (ofLex i).1.val).2 ((ofLex i).2+1)) e

theorem in_blocks : y ∈ Set.range (blocks x) ↔
    ∃ a : Ordinal.{u}, reach x (base a) ∧ y ∈ Set.range (logs (base a)) := by
  constructor
  · rintro ⟨⟨a,n⟩,rfl⟩
    exact ⟨a.val,a.property,n,rfl⟩
  rintro ⟨a,t,n,rfl⟩
  exact ⟨toLex (⟨a,t⟩,n),rfl⟩

theorem index_at (a b : Ordinal.{u}) : reach (base a) (base b) ↔ b ≤ a := by
  constructor
  · rintro ⟨n,h⟩
    by_contra! l
    exact (orbit.spaced (neg_lt_neg (Ordinal.toSurreal.strictMono l)) n).not_le h
  exact fun t => ⟨0, decreasing.antitone t⟩

theorem initial_block (p : Atom (base (0 : Ordinal.{u}))) : outer k p = inner p := by
  apply Scale.coeff_injective
  funext e
  rw [outer_coeff,inner_coeff]
  have eq : Set.range (blocks (base (0 : Ordinal.{u}))) = Set.range (logs (base 0)) := by
    ext y
    rw [in_blocks]
    constructor
    · rintro ⟨a,t,h⟩
      rwa [le_antisymm ((index_at 0 a).mp t) (Ordinal.zero_le _)] at h
    exact fun t => ⟨0,(index_at _ _).mpr le_rfl,t⟩
  rw [eq]

def exponent (p : Atom x) := -outer k p + inner p

def bm (x : Surreal.{u}) := if p : Atom x then candidate (exponent k p) else 0

theorem bm_omega : bm k (Ordinal.toSurreal Ordinal.omega0) = 1 := by
  have q : base (0 : Ordinal.{u}) = Ordinal.toSurreal Ordinal.omega0 := by
    rw [base,Dissertation.B049.emb_zero,neg_zero,Concrete.initial]
  rw [← q,bm,dif_pos (k 0),exponent,initial_block,neg_add_cancel,at_zero]

theorem logs_lt (p : Large x) (n : ℕ) : logs x n < x :=
  decreasing_logs p (Nat.succ_pos n)

theorem high_blocks (p : x ≤ y) : y ∈ Set.range (blocks x) ↔
    ∃ a : Ordinal.{u}, y ∈ Set.range (logs (base a)) := by
  rw [in_blocks]
  constructor
  · exact fun ⟨a,_,v⟩ => ⟨a,v⟩
  rintro ⟨a,n,rfl⟩
  exact ⟨a,⟨0,p.trans (logs_lt (orbit.large _) n).le⟩,n,rfl⟩

theorem high_coeff (p : Atom x) (v : x ≤ e.val) :
    coeff (exponent k p) e = -(if ∃ a : Ordinal.{u}, e.val ∈ Set.range (logs (base a))
      then 1 else 0) := by
  have h : e.val ∉ Set.range (logs x) := by
    rintro ⟨n,t⟩
    exact (logs_lt p.1 n).not_le (v.trans_eq t.symm)
  change e.coordinate (-outer k p + inner p) = _
  rw [map_add,map_neg]
  change -coeff (outer k p) e + coeff (inner p) e = _
  rw [outer_coeff,inner_coeff,if_neg h,add_zero,high_blocks v]

theorem small_difference (p : Atom x) (q : Atom y) :
    ¬ Dom (max x y) (exponent k p - exponent k q) := by
  let z := exponent k p - exponent k q
  intro h
  have t : ∃ a, max x y = omegaMap a := by
    rcases le_total x y with l|l
    · rw [max_eq_right l]; exact q.2 0
    rw [max_eq_left l]; exact p.2 0
  obtain ⟨a,t⟩ := t
  have nz : z ≠ 0 := by
    intro eq
    obtain ⟨n,b⟩ := h
    change |max x y| ≤ n * |z| at b
    rw [eq,abs_zero,mul_zero,t,abs_of_pos (omega_pos _)] at b
    exact (omega_pos _).not_le b
  have l : max x y ≤ omegaMap (ind z) := by
    rw [t] at h ⊢
    exact Dissertation.CutReview.om_strict.monotone ((le_ind_iff nz).mpr h)
  obtain ⟨e,v⟩ := Dissertation.B047.onto (ind z)
  have r := (leading_scale nz).1
  rw [← v,scale_value] at r l
  apply (mem_support e).mp r
  unfold z
  rw [coeff_sub,high_coeff k p ((le_max_left _ _).trans l),
    high_coeff k q ((le_max_right _ _).trans l),sub_self]

theorem large_one (p : Large x) : 1 < x := by simpa only [low_nat,Nat.cast_one] using p 1

theorem pure_exponent (p : Atom x) : PurelyInfinite (exponent k p) := by
  apply pure_add_mem
  · apply pure_neg_mem
    apply pure_iff.mpr
    intro e h
    have ne := e.nonzero_iff.mpr h
    rw [outer_coeff] at ne
    split at ne
    next v =>
      obtain ⟨a,_,n,t⟩ := in_blocks.mp v
      exact (large_one (down (k a).1 (n+1))).trans_eq t
    exact (ne rfl).elim
  apply pure_iff.mpr
  intro e h
  have ne := e.nonzero_iff.mpr h
  rw [inner_coeff] at ne
  split at ne
  next v =>
    obtain ⟨n,t⟩ := v
    exact (large_one (down p.1 (n+1))).trans_eq t
  exact (ne rfl).elim

theorem same_indices (x : Surreal.{u}) : indices (candidate x) = indices x := by
  ext a
  constructor
  · rintro ⟨n,t⟩
    exact ⟨n,((lt_add_one x).trans_le (tangent_le x)).le.trans t⟩
  rintro ⟨n,t⟩
  exact ⟨n+1,by rw [Function.iterate_succ_apply']; exact exponential.2.1.monotone t⟩

theorem same_outer (p : Atom x) (q : Atom (candidate x)) : outer k q = outer k p := by
  have r : Set.range (blocks (candidate x)) = Set.range (blocks x) := by
    ext y
    rw [in_blocks,in_blocks]
    change (∃ a ∈ indices (candidate x), y ∈ Set.range (logs (base a))) ↔
      ∃ a ∈ indices x, y ∈ Set.range (logs (base a))
    rw [same_indices]
  apply Scale.coeff_injective
  funext e
  rw [outer_coeff,outer_coeff,r]

theorem shift_inner (p : Atom x) (q : Atom (candidate x)) : inner q = x + inner p := by
  have r : Set.range (logs (candidate x)) = insert x (Set.range (logs x)) := by
    ext y
    constructor
    · rintro ⟨n,rfl⟩
      rw [logs,Function.iterate_succ_apply,log_exp]
      cases n with
      | zero => exact Set.mem_insert _ _
      | succ n => exact Set.mem_insert_of_mem _ ⟨n,rfl⟩
    rintro (rfl|⟨n,rfl⟩)
    · exact ⟨0,log_exp _⟩
    exact ⟨n+1,by rw [logs,Function.iterate_succ_apply,log_exp]; rfl⟩
  apply Scale.coeff_injective
  funext e
  rw [inner_coeff,r,Scale.coeff_add,Pi.add_apply,inner_coeff,Set.mem_insert_iff]
  by_cases v : e.val = x
  · have h : e.val ∉ Set.range (logs x) := by
      rintro ⟨n,t⟩
      exact (logs_lt p.1 n).ne (t.trans v)
    rw [if_pos (.inl v),if_neg h,add_zero,← v,coeff_of_scale,if_pos rfl]
  have h : coeff x e = 0 :=
    not_ne_iff.mp fun t => v (mono_support (p.2 0) t).symm
  rw [h,zero_add,or_iff_right v]

theorem pre_of_laws
    (data : Truncations.ExpData candidate.{u})
    (add : ∀ a b : Surreal.{u}, candidate (a+b) = candidate a * candidate b)
    (closed : ∀ a : Surreal.{u}, Atom a → Atom (candidate a)) : Pre (bm k) := by
  refine ⟨?_,?_,?_⟩
  · intro a p
    obtain ⟨e,t⟩ := (data.monomials _).mp ⟨_,pure_exponent k p,rfl⟩
    exact ⟨1,zero_lt_one,power e,by rw [bm,dif_pos p,map_one,one_mul,scale_value,t]⟩
  · intro a b p q
    rw [bm,bm,dif_pos p,dif_pos q,log_exp,log_exp]
    exact small_difference k p q
  intro a p
  have q := closed a p
  refine ⟨q,?_⟩
  rw [bm,bm,dif_pos q,dif_pos p,exponent,exponent,same_outer k p q,
    shift_inner p q,add_left_comm,add]

theorem atomic_base (s : Laws.{u}) (a : Ordinal.{u}) : Atom (base a) :=
  (system s).kappa_atomic _

theorem bm_pre (s : Laws.{u}) (data : Truncations.ExpData candidate.{u}) :
    Pre (bm (atomic_base s)) :=
  pre_of_laws _ data s.add (fun _ p => (system s).atom_exp p)

theorem bm_extension (s : Laws.{u}) (data : Truncations.ExpData candidate.{u}) (p : Atom x) :
    Summation.total (atom_sum (bm_pre s data) p).1 = bm (atomic_base s) x :=
  extension (bm_pre s data) p

def priorLogs (a : Ordinal.{u}) (i : Set.Iio a ×ₗ ℕ) :=
  logs (base (ofLex i).1.val) (ofLex i).2

theorem prior_order (a : Ordinal.{u}) : StrictAnti (priorLogs a) := by
  let inc (b : Set.Iio a) : indices (base a) := ⟨b.val,(index_at _ _).mpr b.property.le⟩
  rintro ⟨b,i⟩ ⟨c,j⟩ t
  apply block_order (base a) (a := toLex (inc b,i)) (b := toLex (inc c,j))
  rcases (Prod.Lex.lt_iff (b,i) (c,j)).mp t with h|⟨h,l⟩
  · exact Prod.Lex.left _ _ h
  change b = c at h
  subst c
  exact Prod.Lex.right _ l

include k in
theorem prior_sum (a : Ordinal.{u}) : Summation.Summable (priorLogs a) := by
  letI : WellFoundedLT (Set.Iio a ×ₗ ℕ) := ⟨WellFounded.prod_lex (InvImage.wf Subtype.val Ordinal.lt_wf) Nat.lt_wfRel.wf⟩
  exact decreasing_sum (prior_order a) (fun i => (k (ofLex i).1.val).2 ((ofLex i).2+1))

instance prior_small (a : Ordinal.{u}) : Small.{u} (Set.Iio a ×ₗ ℕ) := by
  haveI := Ordinal.small_Iio a
  exact small_of_injective ofLex.injective

theorem cancel_last (a : Ordinal.{u}) :
    bm k (base a) = candidate (-Summation.total (prior_sum k a)) := by
  have eq : outer k (k a) = Summation.total (prior_sum k a) + inner (k a) := by
    apply Scale.coeff_injective
    funext e
    rw [outer_coeff,Scale.coeff_add,Pi.add_apply,inner_coeff,
      count_once (prior_sum k a) (prior_order a).injective
        (fun i => (k (ofLex i).1.val).2 ((ofLex i).2+1))]
    by_cases h : e.val ∈ Set.range (logs (base a))
    · have hit := (in_blocks (x := base a) (y := e.val)).mpr ⟨a,(index_at _ _).mpr le_rfl,h⟩
      have miss : e.val ∉ Set.range (priorLogs a) := by
        rintro ⟨⟨b,i⟩,t⟩
        obtain ⟨j,w⟩ := h
        have l := separated (neg_lt_neg (Ordinal.toSurreal.strictMono b.property)) (i+1)
        exact ((logs_lt (k a).1 j).trans l).ne (w.trans t.symm)
      rw [if_pos hit,if_pos h,if_neg miss,zero_add]
    have iff : e.val ∈ Set.range (blocks (base a)) ↔ e.val ∈ Set.range (priorLogs a) := by
      rw [in_blocks]
      constructor
      · rintro ⟨b,t,v⟩
        rcases ((index_at _ _).mp t).eq_or_lt with rfl|l
        · exact (h v).elim
        obtain ⟨n,w⟩ := v
        exact ⟨toLex (⟨_,l⟩,n),w⟩
      rintro ⟨⟨b,n⟩,w⟩
      exact ⟨b.val,(index_at _ _).mpr b.property.le,n,w⟩
    rw [if_neg h,add_zero,iff]
  rw [bm,dif_pos (k a),exponent,eq,neg_add,add_assoc,neg_add_cancel,add_zero]

end Dissertation.Phase2.Paths
