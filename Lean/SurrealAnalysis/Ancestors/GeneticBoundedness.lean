import SurrealAnalysis.Adjunction.GeneticAdmission

/-! B061. Construct the small system; no graph, primitive bounds or
Valid hypotheses are arguments of the final results. FieldTrees is
the separate epsilon-subfield input. -/
noncomputable section
universe u
namespace Dissertation.SurdReview.Genetic
open Dissertation.B060 Ordinal

theorem naming_exists (roots : Set Node.{u}) [Small.{u} roots] :
    ∃ D : Naming.{u}, Set.range D.name = ancestors edge roots := by
  let A := ancestors edge roots
  haveI : Small.{u} A := ancestors_small edge roots inferInstance children_small
  let e := equivShrink.{u} A
  let t := fun i => (e.symm i).val
  have mem : ∀ j ∈ A, ∃ k, t k = j := by
    intro j h
    exact ⟨e ⟨j,h⟩,by simp only [t,Equiv.symm_apply_apply]⟩
  have cl : ∀ i j, edge j (t i) → ∃ k, t k = j :=
    fun i j h => mem j (child_mem edge roots (e.symm i).property h)
  refine ⟨⟨_,t,cl⟩,Set.Subset.antisymm ?_ mem⟩
  rintro _ ⟨i,rfl⟩
  exact (e.symm i).property

theorem reaches_valid (roots : Set Node.{u}) [Small.{u} roots] :
    ∃ D : Naming.{u}, Set.range D.name = ancestors edge roots ∧
      WellFounded D.rel ∧ ∀ i, Valid D.rel D.kind D.interp i := by
  obtain ⟨D,e⟩ := naming_exists roots
  exact ⟨D,e,D.wf,D.valid⟩

variable {I : Type u} {ar : I → ℕ} {n : ℕ}

theorem closure_bound (field : FieldTrees.{u}) (roots : Set Node.{u}) [Small.{u} roots] :
    ∃ m : Ordinal.{u}, ∀ j ∈ ancestors edge roots, Invariant j.op m := by
  obtain ⟨D,e⟩ := naming_exists roots
  refine ⟨commonLevel D.rel D.kind D.wf,?_⟩
  rw [← e]
  rintro _ ⟨i,rfl⟩
  exact all_nodes D.rel D.kind D.wf D.interp field D.valid i

theorem uniform_family (field : FieldTrees.{u}) (G : ∀ i, Op.{u} (ar i))
    (ad : ∀ i, Admitted (G i)) :
    ∃ m : Ordinal.{u}, ∀ i, Invariant (G i) m := by
  choose p _ using fun i => minimizing (ad i)
  let t := fun i => node (p i)
  obtain ⟨m,h⟩ := closure_bound field (Set.range t)
  exact ⟨m,fun i => h (t i) (root_mem edge _ (Set.mem_range_self i))⟩

theorem admission_bound (field : FieldTrees.{u}) {f : Op.{u} n} (ad : Admitted f) :
    ∃ m : Ordinal.{u}, Invariant f m := by
  obtain ⟨p⟩ := ad
  obtain ⟨m,h⟩ := closure_bound field {node p}
  exact ⟨m,h (node p) (root_mem edge _ rfl)⟩

theorem unary_family (field : FieldTrees.{u}) (F : I → Surreal.{u} → Surreal.{u})
    (ad : ∀ i, Admitted (liftOne (F i))) :
    ∃ m : Ordinal.{u}, ∀ i, VR (F i) ≤ BVR (F i) ∧ BVR (F i) ≤ ↑m := by
  obtain ⟨m,h⟩ := uniform_family (ar := fun _ => 1) field (fun i => liftOne (F i)) ad
  exact ⟨m,fun i => ⟨(bridge _).1,(lift_bound _ _).mp (h i)⟩⟩

theorem unary_bounded (field : FieldTrees.{u}) (f : Surreal.{u} → Surreal.{u})
    (ad : Admitted (liftOne f)) : VR f < ⊤ ∧ BVR f < ⊤ := by
  obtain ⟨m,h⟩ := admission_bound field ad
  have b := ((lift_bound _ _).mp h).trans_lt (WithTop.coe_lt_top m)
  exact ⟨(bridge f).1.trans_lt b,b⟩

/-! A stricter hierarchy may require uniformity or restrict the allowed
localized expressions. We use its own stages and never infer equality
of its intrinsic minimum with the minimum in the larger language. -/
def previous (S : Ordinal.{u} → Stock.{u}) (α : Ordinal.{u}) : Stock.{u} :=
  fun n f => ∃ β < α, S β n f

def stockAt (S F : Ordinal.{u} → Stock.{u}) (α : Ordinal.{u}) : Stock.{u} :=
  fun n f => previous S α n f ∨ Compose (F α) n f

structure Hierarchy where
  stage : Ordinal.{u} → Stock.{u}
  fresh : Ordinal.{u} → Stock.{u}
  zero : ∀ n f, stage 0 n f ↔ Poly n f
  step : ∀ α, 0 < α → ∀ n f,
    stage α n f ↔ RingHull (Compose (stockAt stage fresh α)) n f
  realize : ∀ α, 0 < α → ∀ n f, fresh α n f →
    ∃ (I : Type u) (ar : I → ℕ) (G : ∀ i, Op (ar i)),
      (∀ i, previous stage α _ (G i)) ∧ Nonempty (Adjunction G f)

namespace Hierarchy
variable (H : Hierarchy.{u}) {α β : Ordinal.{u}} {f : Op.{u} n}

theorem mono (le : β ≤ α) (h : H.stage β n f) : H.stage α n f := by
  rcases le.eq_or_lt with rfl|l
  · exact h
  exact (H.step α ((Ordinal.zero_le _).trans_lt l) _ _).mpr
    (.base (.base (.inl ⟨β,l,h⟩)))

theorem poly (h : Poly n f) : H.stage α n f :=
  H.mono (Ordinal.zero_le _) ((H.zero _ _).mpr h)

theorem positive (pos : 0 < α) :
    H.stage α n f ↔ Compose (stockAt H.stage H.fresh α) n f :=
  (H.step α pos _ _).trans (ring_compose
    (fun _ _ h => .inl ⟨0,pos,(H.zero _ _).mpr h⟩))

theorem subst {k} {g : Op.{u} k} {v : Fin k → Op n}
    (outer : H.stage α k g) (inner : ∀ i, H.stage α n (v i)) :
    H.stage α n (fun x => g (fun i => v i x)) := by
  rcases (Ordinal.zero_le α).eq_or_lt with e|pos
  · subst α
    exact (H.zero _ _).mpr (poly_subst ((H.zero _ _).mp outer)
      (fun i => (H.zero _ _).mp (inner i)))
  exact (H.positive pos).mpr (.subst ((H.positive pos).mp outer)
    (fun i => (H.positive pos).mp (inner i)))

def trace (α : Ordinal.{u}) (p : Presentation f) :=
  ∀ j ∈ ancestors edge {node p}, H.stage α j.arity j.op

def witnessed (α : Ordinal.{u}) : Stock.{u} := fun _ g =>
  ∃ p : Presentation g, grade p ≤ α ∧ H.trace α p

theorem trace_self {p : Presentation f} (h : H.trace α p) : H.stage α n f :=
  h _ (root_mem edge _ rfl)

theorem trace_step (p : Presentation f) (h : H.stage α n f)
    (children : ∀ j ∈ uses p, H.trace α j.code) : H.trace α p := by
  let T : Set Node.{u} := {j | j = node p ∨ H.trace α j.code}
  have closed : ∀ i ∈ T, ∀ j, edge j i → j ∈ T := by
    rintro i (rfl|hi) j d
    · exact Or.inr (children _ d)
    right
    intro q hq
    apply hi
    apply ancestors_least edge {node j.code} (ancestors edge {node i.code}) _ _ hq
    · rintro _ rfl
      exact child_mem edge _ (root_mem edge _ rfl) d
    · exact fun _ a _ b => child_mem edge _ a b
  intro j hj
  have r : {node p} ⊆ T := by rintro _ rfl; exact Or.inl rfl
  rcases ancestors_least edge _ T r closed hj with rfl|t
  · exact h
  · exact H.trace_self t

theorem poly_witness (t : Poly n f) : H.witnessed α n f := by
  induction t with
  | base h => exact h.elim
  | const c =>
    exact ⟨.literal c,by rw [grade]; exact Ordinal.zero_le _,
      H.trace_step _ (H.poly (.const c)) (fun _ h => h.elim)⟩
  | coord i =>
    exact ⟨.coord i,by rw [grade]; exact Ordinal.zero_le _,
      H.trace_step _ (H.poly (.coord i)) (fun _ h => h.elim)⟩
  | add a b l r | sub a b l r | mul a b l r =>
    obtain ⟨p,hp,tp⟩ := l
    obtain ⟨q,hq,tq⟩ := r
    have hh : ∀ j ∈ ({node p,node q} : Set Node), H.trace α j.code := by
      rintro _ (rfl|e)
      · exact tp
      rw [Set.mem_singleton_iff] at e
      subst e
      exact tq
    first
    | exact ⟨.add p q,by rw [grade]; exact max_le hp hq,
        H.trace_step _ (H.poly (.add a b)) hh⟩
    | exact ⟨.sub p q,by rw [grade]; exact max_le hp hq,
        H.trace_step _ (H.poly (.sub a b)) hh⟩
    | exact ⟨.mul p q,by rw [grade]; exact max_le hp hq,
        H.trace_step _ (H.poly (.mul a b)) hh⟩

theorem compose_witness {S : Stock.{u}}
    (gen : ∀ k g, S k g → H.witnessed α k g)
    (t : Compose S n f) : H.witnessed α n f := by
  induction t with
  | base h => exact gen _ _ h
  | subst _ _ l r =>
    obtain ⟨p,hp,tp⟩ := l
    unfold witnessed at r
    choose q hq tq using r
    refine ⟨.comp p q,by rw [grade]; exact max_le hp (Ordinal.iSup_le hq),
      H.trace_step _ (H.subst (H.trace_self tp) (fun i => H.trace_self (tq i))) ?_⟩
    rintro _ (rfl|⟨i,rfl⟩)
    · exact tp
    · exact tq i

theorem stage_witness (s : H.stage α n f) : H.witnessed α n f := by
  induction α using Ordinal.induction generalizing n with
  | h α ih =>
    rcases (Ordinal.zero_le α).eq_or_lt with e|pos
    · subst α
      exact H.poly_witness ((H.zero _ _).mp s)
    apply H.compose_witness _ ((H.positive pos).mp s)
    rintro k g (⟨β,l,t⟩|c)
    · obtain ⟨p,hp,tp⟩ := ih β l t
      exact ⟨p,hp.trans l.le,fun j hj => H.mono l.le (tp j hj)⟩
    apply H.compose_witness _ c
    intro m v fresh
    obtain ⟨J,br,G,hG,⟨t⟩⟩ := H.realize α pos m v fresh
    unfold previous at hG
    choose β lt earlier using hG
    have w := fun i => ih (β i) (lt i) (earlier i)
    unfold witnessed at w
    choose p hp tp using w
    have here : H.stage α m v := (H.positive pos).mpr (.base (.inr (.base fresh)))
    refine ⟨.adj p t,?_,H.trace_step _ here ?_⟩
    · rw [grade]
      exact max_le (Order.one_le_iff_pos.mpr pos)
        (Ordinal.iSup_le fun i => Order.succ_le_iff.mpr ((hp i).trans_lt (lt i)))
    · rintro _ ⟨i,rfl⟩ j hj
      exact H.mono (lt i).le (tp i j hj)

def least (f : Op.{u} n) := sInf {α | H.stage α n f}

theorem least_witness (e : ∃ α, H.stage α n f) :
    H.witnessed (H.least f) n f :=
  H.stage_witness (csInf_mem (s := {α | H.stage α n f}) e)

theorem stage_iff_least (e : ∃ β, H.stage β n f) :
    H.stage α n f ↔ H.least f ≤ α := by
  refine ⟨fun h => csInf_le ⟨0,fun _ _ => Ordinal.zero_le _⟩ h,fun l => ?_⟩
  exact H.mono l (csInf_mem (s := {β | H.stage β n f}) e)

theorem hull_closed {S : Stock.{u}} (h : ∀ k g, S k g → H.stage α k g)
    (t : RingHull (Compose S) n f) : H.stage α n f := by
  have comp : ∀ k g, Compose S k g → H.stage α k g := by
    intro k g c
    induction c with
    | base a => exact h _ _ a
    | subst _ _ l r => exact H.subst l r
  rcases (Ordinal.zero_le α).eq_or_lt with e|pos
  · subst α
    apply (H.zero _ _).mpr
    induction t with
    | base a => exact (H.zero _ _).mp (comp _ _ a)
    | const c => exact .const c
    | coord i => exact .coord i
    | add _ _ l r => exact .add l r
    | sub _ _ l r => exact .sub l r
    | mul _ _ l r => exact .mul l r
  apply (H.step _ pos _ _).mpr
  induction t with
  | base a => exact .base ((H.positive pos).mp (comp _ _ a))
  | const c => exact .const c
  | coord i => exact .coord i
  | add _ _ l r => exact .add l r
  | sub _ _ l r => exact .sub l r
  | mul _ _ l r => exact .mul l r

/-- Choose actual least-stage witnesses simultaneously. The family
rank statement uses the source hierarchy's least stages throughout. -/
theorem choose_roots (G : ∀ i, Op.{u} (ar i)) (e : ∀ i, ∃ β, H.stage β _ (G i)) :
    ∃ p : ∀ i, Presentation (G i),
      (∀ i, H.trace (H.least (G i)) (p i)) ∧
      ∀ R : Stock.{u}, (∀ i, R _ (G i)) →
        (∀ k g, R k g → RingHull (Compose (named (Set.range fun i => node (p i)))) k g) →
        ∀ α, (∀ k g, R k g → H.stage α k g) ↔ (⨆ i, H.least (G i)) ≤ α := by
  have w := fun i => H.least_witness (e i)
  unfold witnessed at w
  choose p _ tp using w
  refine ⟨p,tp,?_⟩
  intro R inc sub β
  constructor
  · intro all
    exact Ordinal.iSup_le fun i => (H.stage_iff_least (e i)).mp (all _ _ (inc i))
  · intro b k g t
    apply H.hull_closed _ (sub k g t)
    rintro m v ⟨q,hq⟩
    let U : Set Node.{u} := {j | ∃ i, j ∈ ancestors edge {node (p i)}}
    have r : Set.range (fun i => node (p i)) ⊆ U := by
      rintro _ ⟨i,rfl⟩
      exact ⟨i,root_mem edge _ rfl⟩
    have c : ∀ j ∈ U, ∀ z, edge z j → z ∈ U := by
      rintro j ⟨i,hj⟩ z d
      exact ⟨i,child_mem edge _ hj d⟩
    obtain ⟨i,hi⟩ := ancestors_least edge _ U r c hq
    exact H.mono ((Ordinal.le_iSup (fun j => H.least (G j)) i).trans b) (tp i _ hi)

theorem hierarchy_bound (field : FieldTrees.{u}) (G : ∀ i, Op.{u} (ar i))
    (e : ∀ i, ∃ β, H.stage β _ (G i)) :
    ∃ m : Ordinal.{u}, ∀ i, Invariant (G i) m := by
  obtain ⟨p,_⟩ := H.choose_roots G e
  exact uniform_family field G (fun i => ⟨p i⟩)

theorem hierarchy_ranks (field : FieldTrees.{u}) (F : I → Surreal.{u} → Surreal.{u})
    (e : ∀ i, ∃ β, H.stage β 1 (liftOne (F i))) :
    ∃ m : Ordinal.{u}, ∀ i, VR (F i) ≤ BVR (F i) ∧ BVR (F i) ≤ ↑m := by
  obtain ⟨m,t⟩ := H.hierarchy_bound (ar := fun _ => 1) field (fun i => liftOne (F i)) e
  exact ⟨m,fun i => ⟨(bridge _).1,(lift_bound _ _).mp (t i)⟩⟩

end Hierarchy

/-- Explicit realization for the full typed language. -/
def full : Hierarchy.{u} where
  stage α _ f := Stage α f
  fresh := New
  zero _ _ := stage_zero
  step _ pos _ _ := positive_stage pos
  realize _ _ _ _ h := h


/-- Use all earlier interpretations as one large signature. -/
abbrev Symbols (S : Stock.{u}) := {p : Σ k, Op.{u} k // S p.1 p.2}

def CanonicalStep (S : Stock.{u}) (f : Op.{u} n) :=
  Nonempty (Adjunction (ar := fun i : Symbols S => i.val.1) (fun i => i.val.2) f)

theorem extract_step {S : Stock.{u}} {f : Op.{u} n} (t : CanonicalStep S f) :
    ∃ (J : Type u) (br : J → ℕ) (G : ∀ j, Op (br j)),
      (∀ j, S _ (G j)) ∧ Nonempty (Adjunction G f) := by
  obtain ⟨a⟩ := t
  obtain ⟨J,s,t⟩ := small_adjunction a
  exact ⟨J,fun j => (s j).val.1,fun j => (s j).val.2,fun j => (s j).property,t⟩

/-- No small signature, dependency relation or level is supplied. The
only adjunction test uses canonical option expressions over earlier
operations. Extra restrictions on the fresh functions are permitted. -/
def ofStages (S F : Ordinal.{u} → Stock.{u})
    (z : ∀ k g, S 0 k g ↔ Poly k g)
    (p : ∀ α, 0 < α → ∀ k g, S α k g ↔ RingHull (Compose (stockAt S F α)) k g)
    (c : ∀ α, 0 < α → ∀ k g, F α k g → CanonicalStep (previous S α) g) : Hierarchy.{u} :=
  ⟨S,F,z,p,fun α pos k g h => extract_step (c α pos k g h)⟩

theorem source_bound (field : FieldTrees.{u}) (S F : Ordinal.{u} → Stock.{u})
    (z : ∀ k g, S 0 k g ↔ Poly k g)
    (p : ∀ α, 0 < α → ∀ k g, S α k g ↔ RingHull (Compose (stockAt S F α)) k g)
    (c : ∀ α, 0 < α → ∀ k g, F α k g → CanonicalStep (previous S α) g)
    (G : ∀ i, Op.{u} (ar i)) (h : ∀ i, ∃ β, S β _ (G i)) :
    ∃ m : Ordinal.{u}, ∀ i, Invariant (G i) m :=
  (ofStages S F z p c).hierarchy_bound field G h

/-- An alternative to the generation argument. A Class closed under
these constructors contains every function generated by them. -/
def Closed (S : Stock.{u}) :=
  (∀ k g, Poly k g → S k g) ∧
  (∀ k g, RingHull (Compose S) k g → S k g) ∧
  ∀ k g, CanonicalStep S g → S k g

theorem admitted_closed : Closed (fun _ g => Admitted.{u} g) := by
  refine ⟨fun _ _ h => (stage_iff.mp (poly_stage (α := 0) h)).1,?_,?_⟩
  · intro k g t
    have comp : ∀ m v, Compose (fun _ f => Admitted f) m v → Admitted.{u} v := by
      intro m v w
      induction w with
      | base a => exact a
      | subst _ _ l r =>
        obtain ⟨p⟩ := l
        exact ⟨.comp p (fun i => Classical.choice (r i))⟩
    induction t with
    | base a => exact comp _ _ a
    | const c => exact ⟨.literal c⟩
    | coord i => exact ⟨.coord i⟩
    | add _ _ l r => exact ⟨.add (Classical.choice l) (Classical.choice r)⟩
    | sub _ _ l r => exact ⟨.sub (Classical.choice l) (Classical.choice r)⟩
    | mul _ _ l r => exact ⟨.mul (Classical.choice l) (Classical.choice r)⟩
  · intro k g t
    obtain ⟨J,br,G,h,⟨a⟩⟩ := extract_step t
    exact ⟨.adj (fun j => Classical.choice (h j)) a⟩

theorem least_class_bound (field : FieldTrees.{u}) (G : ∀ i, Op.{u} (ar i))
    (generated : ∀ i, ∀ S : Stock.{u}, Closed S → S _ (G i)) :
    ∃ m : Ordinal.{u}, ∀ i, Invariant (G i) m :=
  uniform_family field G (fun i => generated i _ admitted_closed)

end Dissertation.SurdReview.Genetic
