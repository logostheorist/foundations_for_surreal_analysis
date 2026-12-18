import SurrealAnalysis.Translation.TranslationCells

/-! B087. The two clauses of reduction on admissible pairs. The upper
bound is computed from any one member, without a supremum of the chain. -/
noncomputable section
universe u
namespace Dissertation.ChainReview
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B045 (dyadic dyadic_zero)
open Dissertation.B060 (length length_ordinal le_length)
local notation "ι" => Ordinal.toSurreal

abbrev Pair := Surreal.{u} × ℝ

def Allowed (p : Pair.{u}) : Prop :=
  p.2 ≠ 0 ∧ (∀ a : Ordinal.{u}, p.1 = ι a → ¬ dyadic p.2)

/-- The word of b begins with the entire word of a followed by a minus. -/
def Follows (b a : Surreal.{u}) : Prop :=
  (∀ j < length a, (word b).sym j = (word a).sym j) ∧ (word b).sym (length a) = 0

def Red (p q : Pair.{u}) : Prop :=
  p.1 < q.1 ∧ (SharedMinus p.1 q.1 ∨ (Follows p.1 q.1 ∧ ¬ dyadic q.2))

theorem follows_same {b a : Surreal.{u}} (lt : b < a) (h : Follows b a) :
    alpha b = alpha a := by
  refine (mono lt.le).eq_of_not_lt ?_
  intro l
  have m := (h.1 _ (l.trans_le (least (le_length a)))).trans (first_plus a l)
  rw [symbol] at m
  split at m
  · rw [if_neg (initial_run b).2] at m
    cases m
  · cases m

theorem follows_ordinal {b : Surreal.{u}} {a : Ordinal.{u}} (lt : b < ι a)
    (eq : alpha b = a) : Follows b (ι a) := by
  subst a
  unfold Follows
  rw [length_ordinal]
  refine ⟨?_,first_minus b lt⟩
  intro j hj
  rw [first_plus b hj,first_plus _ (by rwa [fixed])]

/-- On the stated domain the coefficient condition is automatic at an
ordinal upper endpoint. At every other upper endpoint clause one suffices. -/
theorem reduction_iff {p q : Pair.{u}} (hq : Allowed q) :
    Red p q ↔ p.1 < q.1 ∧ alpha p.1 = alpha q.1 := by
  constructor
  · rintro ⟨lt,h | h⟩
    · have no := (shared_cell lt).mp h
      have l : q.1 < ι (alpha p.1) := lt_of_not_ge (fun le => no ⟨_,major _,le⟩)
      exact ⟨lt,(mono lt.le).antisymm (least l.le)⟩
    · exact ⟨lt,follows_same lt h.1⟩
  · rintro ⟨lt,e⟩
    refine ⟨lt,?_⟩
    rcases (major q.1).eq_or_lt with ord | below
    · right
      exact ⟨ord.symm ▸ follows_ordinal (lt.trans_eq ord) e,hq.2 _ ord⟩
    · left
      apply (shared_cell lt).mpr
      rintro ⟨a,x,y⟩
      exact below.not_le ((toSurreal.monotone (e ▸ least x : alpha q.1 ≤ a)).trans y)

def Chain (C : Set Pair.{u}) : Prop :=
  (∀ p ∈ C, Allowed p) ∧ ∀ p ∈ C, ∀ q ∈ C, p = q ∨ Red p q ∨ Red q p

def LeastBound (C : Set Pair.{u}) (a : Ordinal.{u}) : Prop :=
  (∀ p ∈ C, p.1 ≤ ι a) ∧ ∀ b : Ordinal.{u}, (∀ p ∈ C, p.1 ≤ ι b) → a ≤ b

def Greatest (C : Set Pair.{u}) (q : Pair.{u}) : Prop :=
  q ∈ C ∧ ∀ p ∈ C, p = q ∨ Red p q

def Above (C : Set Pair.{u}) (q : Pair.{u}) : Prop :=
  Allowed q ∧ ∀ p ∈ C, Red p q

variable {C : Set Pair.{u}} {p q : Pair.{u}} {a : Ordinal.{u}}

theorem constant (h : Chain C) (hp : p ∈ C) (hq : q ∈ C) : alpha p.1 = alpha q.1 := by
  rcases h.2 p hp q hq with rfl | r | r
  · rfl
  · exact ((reduction_iff (h.1 _ hq)).mp r).2
  · exact ((reduction_iff (h.1 _ hp)).mp r).2.symm

theorem same_coordinate (h : Chain C) (hp : p ∈ C) (hq : q ∈ C) (e : p.1 = q.1) :
    p = q := by
  rcases h.2 p hp q hq with eq | r | r
  · exact eq
  · exact (r.1.ne e).elim
  · exact (r.1.ne e.symm).elim

theorem bound_iff (h : Chain C) (hp : p ∈ C) : LeastBound C a ↔ a = alpha p.1 := by
  have b : ∀ q ∈ C, q.1 ≤ ι (alpha p.1) := by
    intro q hq
    rw [constant h hp hq]
    exact major _
  constructor
  · intro l
    exact (l.2 _ b).antisymm (least (l.1 p hp))
  · rintro rfl
    exact ⟨b,fun _ hb => least (hb p hp)⟩

theorem unique_bound (h : Chain C) (ne : C.Nonempty) : ∃! a, LeastBound C a := by
  obtain ⟨p,hp⟩ := ne
  exact ⟨_,(bound_iff h hp).mpr rfl,fun _ ha => (bound_iff h hp).mp ha⟩

theorem greatest_iff (h : Chain C) (hq : q ∈ C) :
    Greatest C q ↔ ∀ p ∈ C, p.1 ≤ q.1 := by
  constructor
  · intro g p hp
    rcases g.2 p hp with rfl | r
    · exact le_rfl
    · exact r.1.le
  · intro high
    refine ⟨hq,fun p hp => ?_⟩
    rcases h.2 p hp q hq with e | r | r
    · exact Or.inl e
    · exact Or.inr r
    · exact (r.1.not_le (high p hp)).elim

theorem attained (h : Chain C) (b : LeastBound C a) (hq : q ∈ C) (e : q.1 = ι a) :
    Greatest C q := (greatest_iff h hq).mpr (by rw [e]; exact b.1)

theorem ordinal_terminal (e : p.1 = ι a) (hq : Allowed q) : ¬ Red p q := by
  intro r
  obtain ⟨lt,same⟩ := (reduction_iff hq).mp r
  rw [e,fixed] at same
  exact lt.not_le (by rw [e,same]; exact major _)

theorem insert_chain (h : Chain C) (hq : Allowed q)
    (rel : ∀ p ∈ C, Red p q ∨ Red q p) : Chain (insert q C) := by
  constructor
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hq
    · exact h.1 _ hp
  · intro p hp r hr
    rcases Set.mem_insert_iff.mp hp with ep | cp <;>
      rcases Set.mem_insert_iff.mp hr with er | cr
    · exact Or.inl (ep.trans er.symm)
    · exact Or.inr (ep.symm ▸ (rel _ cr).symm)
    · exact Or.inr (er.symm ▸ rel _ cp)
    · exact h.2 _ cp _ cr

theorem extend (h : Chain C) (b : LeastBound C a) (miss : ∀ p ∈ C, p.1 ≠ ι a)
    {r : ℝ} (hr : ¬ dyadic r) :
    Above C (ι a,r) ∧ Chain (insert (ι a,r) C) ∧ Greatest (insert (ι a,r) C) (ι a,r) ∧
      ¬ ∃ q, Above (insert (ι a,r) C) q := by
  have ok : Allowed (ι a,r) := ⟨fun (e : r = 0) => hr (e.symm ▸ dyadic_zero),fun _ _ => hr⟩
  have all : ∀ p ∈ C, Red p (ι a,r) := by
    intro p hp
    apply (reduction_iff ok).mpr
    exact ⟨(b.1 p hp).lt_of_ne (miss p hp),
      ((bound_iff h hp).mp b).symm.trans (fixed _).symm⟩
  refine ⟨⟨ok,all⟩,insert_chain h ok (fun p hp => Or.inl (all p hp)),
    ⟨Set.mem_insert _ _,?_⟩,?_⟩
  · intro p hp
    exact (Set.mem_insert_iff.mp hp).imp_right (all p)
  · rintro ⟨q,good,higher⟩
    exact ordinal_terminal (p := (ι a,r)) rfl good (higher _ (Set.mem_insert _ _))

theorem third : ¬ dyadic (1/3) := by
  rintro ⟨n,k,h⟩
  have e : (2:ℝ)^n = 3 * (k:ℝ) := by linarith
  have f : (2:ℤ)^n = 3 * k := by exact_mod_cast e
  clear e h
  induction n generalizing k with
  | zero => rw [pow_zero] at f; omega
  | succ n ih =>
    rw [pow_succ] at f
    exact ih (k/2) (by omega)

theorem closed_iff (h : Chain C) (b : LeastBound C a) :
    (¬ ∃ q, Above C q) ↔ ∃ p ∈ C, p.1 = ι a := by
  constructor
  · intro stop
    by_contra! miss
    exact stop ⟨_,(extend h b miss third).1⟩
  · rintro ⟨p,hp,e⟩ ⟨q,ok,all⟩
    exact ordinal_terminal e ok (all _ hp)

/-- Maximality in the ambient relation, independent of the chain. -/
theorem maximal_iff (p : Pair.{u}) :
    (¬ ∃ q, Allowed q ∧ Red p q) ↔ ∃ a : Ordinal.{u}, p.1 = ι a := by
  constructor
  · intro stop
    refine ⟨alpha p.1,(major p.1).eq_of_not_lt ?_⟩
    intro lt
    let q : Pair.{u} := (ι (alpha p.1),1/3)
    have ok : Allowed q := ⟨by change (1:ℝ)/3 ≠ 0; norm_num,fun _ _ => third⟩
    exact stop ⟨q,ok,(reduction_iff ok).mpr ⟨lt,(fixed _).symm⟩⟩
  · rintro ⟨a,e⟩ ⟨q,ok,red⟩
    exact ordinal_terminal e ok red

end Dissertation.ChainReview
