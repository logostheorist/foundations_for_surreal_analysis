import SurrealAnalysis.Ordinals.OmegaMap
import SurrealAnalysis.Pairs.PowerAdd

/-! B083. The quantifier in Graph ranges over a specified domain.
It characterizes the actual Conway exponent even after restriction to
any strict limit tree. Closure of the language is a separate question. -/
noncomputable section
universe u
namespace Dissertation.LeaderGraph
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg)
variable {x y z a b : Surreal.{u}} {T : Ordinal.{u}}

def Graph (K : Surreal.{u} → Prop) (x y : Surreal.{u}) :=
  x ≠ 0 ∧ ∀ t, K t →
    (t < y → omegaMap t < |x|) ∧ (y < t → |x| < omegaMap t)

def Leader (x y : Surreal.{u}) := Dom x (omegaMap y) ∧ Dom (omegaMap y) x

theorem old_fails (P : Surreal.{u} → Surreal.{u} → Surreal.{u} → Prop) :
    ¬ (∀ z w, ∃ v, x ≠ 0 ∧ 0 < z ∧ P z w v) := by
  intro h
  obtain ⟨_,_,h0,_⟩ := h 0 0
  exact lt_irrefl _ h0

theorem scale_order (h : a < b) : ¬ Dom (omegaMap b) (omegaMap a) := by
  obtain ⟨e,rfl⟩ := onto a
  obtain ⟨f,rfl⟩ := onto b
  rw [scale_value,scale_value]
  exact Scale.smaller (power_lt.mp h)

theorem leader_exists (hx : x ≠ 0) : ∃ y, Leader x y := by
  obtain ⟨e,h,k⟩ := Scale.exists_scale hx
  exact ⟨power e, by rw [Leader, scale_value]; exact ⟨h,k⟩⟩

theorem leader_ne (h : Leader x y) : x ≠ 0 := by
  have p := (onto y).choose.pos
  obtain ⟨n,g⟩ := h.2
  rintro rfl
  have hp : 0 < omegaMap y := p
  rw [abs_of_pos hp,abs_zero,mul_zero] at g
  exact hp.not_le g

theorem leader_bound (h : Leader x y) :
    length y ≤ length (omegaMap y) ∧ length (omegaMap y) ≤ length x := by
  refine ⟨omega_lower y,?_⟩
  have l : length |x| = length x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,length_neg]
  apply le_trans _ l.le
  exact (onto y).choose.first _ (abs_pos.mpr (leader_ne h))
    ((Dom.of_le (abs_abs x).le).trans h.1) (h.2.trans (Dom.of_le (abs_abs x).ge))

theorem valid (K : Surreal.{u} → Prop) (h : Leader x y) : Graph K x y := by
  refine ⟨leader_ne h,fun t _ => ⟨?_,?_⟩⟩
  · intro l
    by_contra! bad
    exact scale_order l (h.2.trans (Dom.of_le (bad.trans (le_abs_self _))))
  · intro l
    by_contra! bad
    have pos : 0 < omegaMap t := (onto t).choose.pos
    exact scale_order l ((Dom.of_le ((abs_of_pos pos).trans_le bad)).trans h.1)

def Dense (K : Surreal.{u} → Prop) :=
  ∀ a b, K a → K b → a < b → ∃ t, K t ∧ a < t ∧ t < b

theorem unique {K : Surreal.{u} → Prop} (d : Dense K) (ha : K a) (hb : K b)
    (p : Graph K x a) (q : Graph K x b) : a = b := by
  have no_lt : ∀ c e, K c → K e → Graph K x c → Graph K x e → ¬ c < e := by
    intro c e hc he u v l
    obtain ⟨t,ht,m,n⟩ := d c e hc he l
    exact lt_asymm ((u.2 t ht).2 m) ((v.2 t ht).1 n)
  exact le_antisymm (le_of_not_gt (no_lt _ _ hb ha q p)) (le_of_not_gt (no_lt _ _ ha hb p q))

theorem dense_limit (lim : IsLimit T) : Dense (fun t => length t < T) := by
  intro c e hc he lt
  let L := fun _ : PUnit.{u+1} => c
  let R := fun _ : PUnit.{u+1} => e
  obtain ⟨b,l,r⟩ := interpolate L R (fun _ _ => lt)
  let A := Set.Ioo c e
  have h : (length '' A).Nonempty := ⟨_,b,⟨l .unit,r .unit⟩,rfl⟩
  obtain ⟨t,ht,m⟩ := csInf_mem h
  refine ⟨t,?_,ht⟩
  have bound := birth_of_simplest L R t (fun _ _ => lt)
    (fun y p q => m.trans_le (csInf_le' (s := length '' A) ⟨y,⟨p .unit,q .unit⟩,rfl⟩))
    (max (length c) (length e) + 1)
    (fun _ => Order.lt_succ_of_le (le_max_left _ _))
    (fun _ => Order.lt_succ_of_le (le_max_right _ _))
  exact bound.trans_lt (lim.succ_lt (max_lt hc he))

theorem graph_iff {K : Surreal.{u} → Prop} (dense : Dense K)
    (closed : ∀ t, length t ≤ length x → K t) (hy : K y) :
    Graph K x y ↔ Leader x y := by
  refine ⟨fun p => ?_, valid K⟩
  obtain ⟨a,h⟩ := leader_exists p.1
  have bd := leader_bound h
  rwa [unique dense hy (closed a (bd.1.trans bd.2)) p (valid K h)]

theorem tree_graph (lim : IsLimit T) (hx : length x < T) (hy : length y < T) :
    Graph (fun t => length t < T) x y ↔ Leader x y :=
  graph_iff (dense_limit lim) (fun _ h => h.trans_lt hx) hy

theorem tree_witness (lim : IsLimit T) (hx : length x < T) (nz : x ≠ 0) :
    ∃! y, length y < T ∧ Graph (fun t => length t < T) x y := by
  obtain ⟨a,h⟩ := leader_exists nz
  have bd := leader_bound h
  have ha := bd.1.trans_lt (bd.2.trans_lt hx)
  exact ⟨a,⟨ha,valid _ h⟩,fun _ b => unique (dense_limit lim) b.1 ha b.2 (valid _ h)⟩

theorem leader_mul (p : Leader x a) (q : Leader y b) : Leader (x*y) (a+b) := by
  obtain ⟨e,rfl⟩ := onto a
  obtain ⟨f,rfl⟩ := onto b
  rw [Leader,← power_add,scale_value]
  rw [Leader,scale_value] at p q
  exact ⟨times p.1 q.1,times p.2 q.2⟩

theorem leader_add (p : Leader x a) (q : Leader y b) (h : Leader (x+y) z) :
    z ≤ max a b := by
  have weak (r s : Surreal.{u}) (w : r ≤ s) : Dom (omegaMap r) (omegaMap s) := by
    rcases w.eq_or_lt with rfl|l
    · exact Dom.refl _
    exact (Dom.total _ _).resolve_right (scale_order l)
  by_contra! bad
  exact scale_order bad (h.2.trans ((p.1.trans (weak _ _ (le_max_left _ _))).add
    (q.1.trans (weak _ _ (le_max_right _ _)))))

end Dissertation.LeaderGraph
