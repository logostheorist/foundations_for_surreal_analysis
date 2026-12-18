import SurrealAnalysis.Ancestors.PresentationGeneration

/-! B060. Simultaneous composition at all finite arities as in Definition 55.
At positive stages the earlier stock already includes binary addition,
subtraction and multiplication. This argument does not apply to a ring
on an arbitrary family of unary generators. -/
noncomputable section
universe u
namespace Dissertation.SurdReview.Genetic
open Ordinal
abbrev Stock := ∀ n, Op.{u} n → Prop

inductive Compose (S : Stock.{u}) : ∀ n, Op.{u} n → Prop
  | base {n f} : S n f → Compose S n f
  | subst {k n} {g : Op k} {v : Fin k → Op n} :
      Compose S k g → (∀ i, Compose S n (v i)) → Compose S n (fun x => g (fun i => v i x))

inductive RingHull (S : Stock.{u}) : ∀ n, Op.{u} n → Prop
  | base {n f} : S n f → RingHull S n f
  | const {n} (c) : RingHull S n (fun _ => c)
  | coord {n} (i : Fin n) : RingHull S n (fun x => x i)
  | add {n} {f g : Op n} : RingHull S n f → RingHull S n g → RingHull S n (fun x => f x + g x)
  | sub {n} {f g : Op n} : RingHull S n f → RingHull S n g → RingHull S n (fun x => f x - g x)
  | mul {n} {f g : Op n} : RingHull S n f → RingHull S n g → RingHull S n (fun x => f x * g x)

abbrev Poly : Stock.{u} := RingHull (fun _ _ => False)
variable {n k : ℕ} {f : Op.{u} n} {S : Stock.{u}} {α : Ordinal.{u}}

theorem poly_subst {g : Op.{u} k} (h : Poly k g)
    {v : Fin k → Op n} (a : ∀ i, Poly n (v i)) : Poly n (fun x => g (fun i => v i x)) := by
  induction h with
  | base h => exact h.elim
  | const c => exact .const c
  | coord i => exact a i
  | add _ _ l r => exact .add l r
  | sub _ _ l r => exact .sub l r
  | mul _ _ l r => exact .mul l r

private theorem binary (h : ∀ k g, Poly k g → S k g)
    (op : Surreal.{u} → Surreal.{u} → Surreal.{u})
    (p : Poly 2 (fun x => op (x 0) (x 1))) {a b : Op n}
    (l : Compose S n a) (r : Compose S n b) : Compose S n (fun x => op (a x) (b x)) := by
  let v : Fin 2 → Op n := fun i => if i = 0 then a else b
  have t : ∀ i, Compose S n (v i) := by
    intro i
    unfold v
    split
    · exact l
    · exact r
  exact Compose.subst (.base (h _ _ p)) t

theorem ring_compose (h : ∀ k g, Poly k g → S k g) :
    RingHull (Compose S) n f ↔ Compose S n f := by
  refine ⟨fun t => ?_,.base⟩
  induction t with
  | base t => exact t
  | const c => exact .base (h _ _ (.const c))
  | coord i => exact .base (h _ _ (.coord i))
  | add _ _ l r => exact binary h (· + ·) (.add (.coord 0) (.coord 1)) l r
  | sub _ _ l r => exact binary h (· - ·) (.sub (.coord 0) (.coord 1)) l r
  | mul _ _ l r => exact binary h (· * ·) (.mul (.coord 0) (.coord 1)) l r

theorem stage_subst {g : Op.{u} k} (hg : Stage α g)
    {v : Fin k → Op n} (a : ∀ i, Stage α (v i)) :
    Stage α (fun x => g (fun i => v i x)) := by
  obtain ⟨p,hp⟩ := hg
  choose q hq using a
  exact ⟨.comp p q,by rw [grade]; exact max_le hp (Ordinal.iSup_le hq)⟩

theorem poly_stage (h : Poly n f) : Stage α f := by
  induction h with
  | base h => exact h.elim
  | const c => exact ⟨.literal c,by rw [grade]; exact Ordinal.zero_le _⟩
  | coord i => exact ⟨.coord i,by rw [grade]; exact Ordinal.zero_le _⟩
  | add _ _ l r | sub _ _ l r | mul _ _ l r =>
    obtain ⟨p,hp⟩ := l
    obtain ⟨q,hq⟩ := r
    first
    | exact ⟨.add p q,by rw [grade]; exact max_le hp hq⟩
    | exact ⟨.sub p q,by rw [grade]; exact max_le hp hq⟩
    | exact ⟨.mul p q,by rw [grade]; exact max_le hp hq⟩

/-- The positive-stage stock. Adjunction is parameterized by actual
earlier operations, including nullary coefficients. -/
def Earlier (α : Ordinal.{u}) : Stock.{u} := fun _ f => ∃ β < α, Stage β f

def New (α : Ordinal.{u}) : Stock.{u} := fun _ f =>
  ∃ (I : Type u) (ar : I → ℕ) (G : ∀ i, Op (ar i)),
    (∀ i, Earlier α _ (G i)) ∧ Nonempty (Adjunction G f)

def Seeds (α : Ordinal.{u}) : Stock.{u} := fun k g => Earlier α k g ∨ Compose (New α) k g

private theorem compose_stage (h : ∀ k g, S k g → Stage α g) (c : Compose S n f) :
    Stage α f := by
  induction c with
  | base t => exact h _ _ t
  | subst _ _ l r => exact stage_subst l r

theorem stage_zero : Stage 0 f ↔ Poly n f := by
  refine ⟨?_,poly_stage⟩
  rintro ⟨p,h⟩
  induction p with
  | literal c => exact .const c
  | coord i => exact .coord i
  | add _ _ l r | sub _ _ l r | mul _ _ l r =>
    rw [grade,max_le_iff] at h
    first
    | exact .add (l h.1) (r h.2)
    | exact .sub (l h.1) (r h.2)
    | exact .mul (l h.1) (r h.2)
  | comp _ a l r =>
    rw [grade,max_le_iff] at h
    exact poly_subst (l h.1) (fun i => r i ((Ordinal.le_iSup (fun j => grade (a j)) i).trans h.2))
  | adj =>
    rw [grade,max_le_iff] at h
    exact (one_pos.not_le h.1).elim

theorem positive_stage (pos : 0 < α) :
    Stage α f ↔ RingHull (Compose (Seeds α)) n f := by
  have poly : ∀ k g, Poly k g → Seeds α k g :=
    fun _ _ h => .inl ⟨0,pos,poly_stage h⟩
  rw [ring_compose poly]
  constructor
  · rintro ⟨p,h⟩
    induction p with
    | literal c => exact .base (poly _ _ (.const c))
    | coord i => exact .base (poly _ _ (.coord i))
    | add _ _ l r | sub _ _ l r | mul _ _ l r =>
      rw [grade,max_le_iff] at h
      first
      | exact binary poly (· + ·) (.add (.coord 0) (.coord 1)) (l h.1) (r h.2)
      | exact binary poly (· - ·) (.sub (.coord 0) (.coord 1)) (l h.1) (r h.2)
      | exact binary poly (· * ·) (.mul (.coord 0) (.coord 1)) (l h.1) (r h.2)
    | comp _ a l r =>
      rw [grade,max_le_iff] at h
      exact .subst (l h.1) (fun i => r i ((Ordinal.le_iSup (fun j => grade (a j)) i).trans h.2))
    | @adj _ _ I ar G a t _ =>
      rw [grade,max_le_iff] at h
      refine .base (.inr (.base ⟨I,ar,G,?_,⟨t⟩⟩))
      intro i
      exact ⟨grade (a i),Order.succ_le_iff.mp ((Ordinal.le_iSup
        (fun j => Order.succ (grade (a j))) i).trans h.2),a i,le_rfl⟩
  · apply compose_stage
    rintro k g (⟨β,l,p,d⟩|c)
    · exact ⟨p,d.trans l.le⟩
    apply compose_stage _ c
    rintro m v ⟨I,ar,G,a,⟨t⟩⟩
    choose β lt s using a
    choose p hp using s
    refine ⟨.adj p t,?_⟩
    rw [grade]
    exact max_le (by simpa using Order.succ_le_iff.mpr pos)
      (Ordinal.iSup_le fun i => Order.succ_le_iff.mpr ((hp i).trans_lt (lt i)))

theorem hull_stage (h : ∀ k g, S k g → Stage α g) (t : RingHull (Compose S) n f) :
    Stage α f := by
  induction t with
  | base c => exact compose_stage h c
  | const c => exact poly_stage (.const c)
  | coord i => exact poly_stage (.coord i)
  | add _ _ l r | sub _ _ l r | mul _ _ l r =>
    obtain ⟨p,hp⟩ := l
    obtain ⟨q,hq⟩ := r
    first
    | exact ⟨.add p q,by rw [grade]; exact max_le hp hq⟩
    | exact ⟨.sub p q,by rw [grade]; exact max_le hp hq⟩
    | exact ⟨.mul p q,by rw [grade]; exact max_le hp hq⟩

def named (roots : Set Node.{u}) : Stock.{u} :=
  fun _ g => ∃ p : Presentation g, node p ∈ ancestors edge roots

/-- Characterize the least common stage by its upper bounds. This
covers any intermediate ring, even when not closed under substitution.
RingHull allows extra coefficients here solely for an upper bound. -/
theorem family_stage (roots : Set Node.{u}) [Small.{u} roots]
    (minimal : ∀ i ∈ roots, grade i.code = generation i.op)
    (R : Stock.{u}) (inc : ∀ i ∈ roots, R i.arity i.op)
    (sub : ∀ k g, R k g → RingHull (Compose (named roots)) k g) :
    (∀ k g, R k g → Stage α g) ↔ (⨆ i : roots, generation i.val.op) ≤ α := by
  constructor
  · intro h
    exact Ordinal.iSup_le fun i => (stage_iff.mp (h _ _ (inc i.val i.property))).2
  · intro h k g t
    apply hull_stage _ (sub k g t)
    rintro m v ⟨p,hp⟩
    refine ⟨p,ancestor_grade (j := node p) ?_ hp⟩
    intro i hi
    rw [minimal i hi]
    exact (Ordinal.le_iSup (fun j : roots => generation j.val.op) ⟨i,hi⟩).trans h

end Dissertation.SurdReview.Genetic
