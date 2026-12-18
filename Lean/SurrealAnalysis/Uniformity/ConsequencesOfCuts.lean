import SurrealAnalysis.Tameness.Extended

/-! The birthday rule, a countable family of polynomial options, and negation.
The ordinal image is always interpreted in the same surreal quotient. -/
noncomputable section
universe u
namespace Dissertation.CutReview
open Ordinal Dissertation.SurdReview Dissertation.B025 Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_zero length_neg length_ordinal le_length VR)
open scoped Classical

/-- B005. Evaluate already computed birthdays on the supplied options. -/
def rule (A : Sides.{u}) : Sides.{u} :=
  ⟨(fun x => toSurreal (length x)) '' (A.L ∪ A.R), ∅⟩

theorem birthday_canonical (x : Surreal.{u}) :
    Presents (rule (canonical x)) (toSurreal (length x)) := by
  refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
  · rintro _ ⟨z,h,rfl⟩
    exact toSurreal.strictMono (prior_shorter (h.elim And.left And.left))
  intro y h
  rw [length_ordinal]
  by_contra! l
  obtain ⟨z,e,w⟩ := realise_prefix (word x) (length y) l.le
  have p : Prior z x := by
    have t : length z < length x := e.trans_lt l
    refine ⟨⟨t.le,?_⟩,fun k => t.ne (congrArg length k)⟩
    intro j hj
    have q := w j (hj.trans_eq e)
    rw [Word.sym,Word.sym,if_pos hj,if_pos (show j < (word x).len from hj.trans t)] at q
    split_ifs at q <;> simp_all
  have a : z ∈ (canonical x).L ∪ (canonical x).R :=
    (lt_or_gt_of_ne p.2).elim (fun v => Or.inl ⟨p,v⟩) (fun v => Or.inr ⟨p,v⟩)
  have bad : toSurreal (length z) < y := h.1 _ ⟨z,a,rfl⟩
  rw [e] at bad
  exact bad.not_le (le_length y)

theorem birthday_counterexample :
    ∃ A B : Sides.{u}, Presents A 0 ∧ Presents B 0 ∧
      Presents (rule A) 0 ∧ Presents (rule B) (toSurreal 2) ∧
      (0 : Surreal.{u}) ≠ toSurreal 2 := by
  let e : Surreal.{u} := toSurreal 1
  have le : length e = 1 := length_ordinal _
  have zero_min : ∀ x : Surreal.{u}, length 0 ≤ length x := by
    intro x
    rw [length_zero]
    exact Ordinal.zero_le _
  refine ⟨⟨∅,∅⟩,⟨{-e},{e}⟩,⟨⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
    fun y _ => zero_min y⟩,⟨⟨?_,?_⟩,fun y _ => zero_min y⟩,⟨⟨?_,fun _ h => False.elim h⟩,
    fun y _ => zero_min y⟩,⟨⟨?_,fun _ h => False.elim h⟩,?_⟩,?_⟩
  · rintro _ rfl
    exact neg_lt_zero.mpr one_pos
  · rintro _ rfl
    exact one_pos
  · rintro _ ⟨x,h,_⟩
    exact False.elim (h.elim id id)
  · rintro _ ⟨x,h,rfl⟩
    apply toSurreal.strictMono
    rcases h with h|h
    · change x = -e at h
      rw [h,length_neg,le]
      exact one_lt_two
    · change x = e at h
      rw [h,le]
      exact one_lt_two
  · intro y hy
    have h := hy.1 _ ⟨e,Or.inr rfl,rfl⟩
    change toSurreal (length e) < y at h
    rw [le] at h
    rw [length_ordinal,← Ordinal.succ_one]
    exact Order.succ_le_iff.mpr (toSurreal.lt_iff_lt.mp (h.trans_le (le_length y)))
  · rw [← Dissertation.B049.emb_zero]
    exact (toSurreal.strictMono (show (0 : Ordinal.{u}) < 2 from zero_lt_two)).ne

/- B127. The polynomial version uses only literals and one coordinate. -/
open Dissertation.SurdReview.Genetic
def indicator (x : Surreal.{u}) : Surreal.{u} :=
  if ∃ n : ℕ, x = (n : Surreal) then toSurreal 1 else 0

def literals (i : ULift.{u} ℕ) : Op.{u} 0 := fun _ => i.down

def left : Family (ar := fun _ => 0) literals (fun x : Inputs.{u} 1 => indicator (x 0)) where
  index := ULift.{u} ℕ
  slots := fun _ => ⟨fun _ => False, fun _ => False⟩
  value := fun i x _ => (0 : ℕ) - ((x 0) - i.down) * ((x 0) - i.down)
  syntax_ok := by
    intro i
    let lit := fun k : ULift.{u} ℕ => Expr.app (G := literals) (ar := fun _ => 0)
      (f := fun x : Inputs 1 => indicator (x 0)) (m := ⟨fun _ => False,fun _ => False⟩)
      k (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have d := Expr.sub (.coord 0) (lit i)
    exact Expr.sub (lit ⟨0⟩) (.mul d d)

def right : Family (ar := fun _ => 0) literals (fun x : Inputs.{u} 1 => indicator (x 0)) where
  index := PEmpty
  slots := fun i => nomatch i
  value := fun i => nomatch i
  syntax_ok := fun i => nomatch i

theorem eval_indicator (x : Inputs.{u} 1) :
    Presents (cuts left right x) (indicator (x 0)) := by
  have r : ∀ y : Surreal.{u}, ∀ t ∈ (cuts left right x).R, y < t :=
    fun _ _ ⟨i,_⟩ => PEmpty.elim i.fst
  by_cases h : ∃ n : ℕ, x 0 = (n : Surreal)
  · rw [indicator,if_pos h]
    refine ⟨⟨?_,r _⟩,?_⟩
    · rintro _ ⟨⟨i,_⟩,rfl⟩
      change ((0 : ℕ) : Surreal) - (x 0 - i.down) * (x 0 - i.down) < _
      rw [Nat.cast_zero]
      exact (sub_nonpos.mpr (mul_self_nonneg _)).trans_lt one_pos
    · intro y hy
      obtain ⟨n,hn⟩ := h
      have pos : 0 < y := by
        apply hy.1
        refine ⟨⟨⟨n⟩,(fun i => False.elim i.property),(fun i => False.elim i.property)⟩,?_⟩
        change ((0 : ℕ) : Surreal) - (x 0 - n) * (x 0 - n) = 0
        rw [Nat.cast_zero,hn,_root_.sub_self,zero_mul,_root_.sub_self]
      rw [length_ordinal,← Ordinal.succ_zero]
      apply Order.succ_le_iff.mpr
      apply toSurreal.lt_iff_lt.mp
      rw [Dissertation.B049.emb_zero]
      exact pos.trans_le (le_length y)
  · rw [indicator,if_neg h]
    refine ⟨⟨?_,r _⟩,fun _ _ => ?_⟩
    · rintro _ ⟨⟨i,_⟩,rfl⟩
      change ((0 : ℕ) : Surreal) - (x 0 - i.down) * (x 0 - i.down) < 0
      rw [Nat.cast_zero]
      exact sub_neg.mpr (mul_self_pos.mpr (sub_ne_zero.mpr (fun e => h ⟨_,e⟩)))
    · rw [length_zero]
      exact Ordinal.zero_le _

theorem admitted : Admitted (fun x : Inputs.{u} 1 => indicator (x 0)) :=
  ⟨Presentation.adj (ar := fun _ => 0) (G := literals)
    (fun _ => .literal _) ⟨left,right,fun x => (eval_indicator x).1,
      fun x => inverse_domination (eval_indicator x)⟩⟩

theorem ranks : BVR indicator.{u} = 0 ∧ VR indicator.{u} = 0 := by
  have h : BVR indicator.{u} ≤ 0 := by
    apply (uniform_iff _ 0).mpr
    intro a x _
    unfold indicator
    split
    · rw [length_ordinal]
      exact Dissertation.B060.one_lt_phi (Ordinal.succ_pos _) _
    · rw [length_zero]
      exact Dissertation.B060.phi_pos (Ordinal.succ_pos _) _
  exact ⟨h.antisymm bot_le,((bridge _).1.trans h).antisymm bot_le⟩

def X : Set Surreal.{u} := {x | -1 < x ∧ x < toSurreal omega0 ∧ toSurreal 1 ≤ indicator x}

theorem finite_value (n : ℕ) : toSurreal (n : Ordinal.{u}) = (n : Surreal) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,Dissertation.B049.emb_zero]
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (emb_succ _).trans (congrArg (· + 1) ih)

theorem finite_lt (n : ℕ) : (n : Surreal.{u}) < toSurreal omega0 := by
  rw [← finite_value]
  exact toSurreal.strictMono (nat_lt_omega0 n)

theorem trace_eq : X.{u} = Set.range (fun n : ℕ => (n : Surreal.{u})) := by
  ext x
  constructor
  · intro h
    have e := h.2.2
    unfold indicator at e
    split at e
    next he => obtain ⟨n,hn⟩ := he; exact ⟨n,hn.symm⟩
    next => exact (one_pos.not_le e).elim
  · rintro ⟨n,rfl⟩
    refine ⟨(neg_lt_zero.mpr zero_lt_one).trans_le (Nat.cast_nonneg _),finite_lt n,?_⟩
    rw [indicator,if_pos (show ∃ k : ℕ, (n : Surreal.{u}) = k from ⟨n,rfl⟩)]

theorem no_sup (s : Surreal.{u}) : ¬ IsLUB X s := by
  rw [trace_eq]
  intro h
  have lower : s ≤ s - 1 := h.2 (by
    rintro _ ⟨n,rfl⟩
    exact le_sub_iff_add_le.mpr (by
      rw [← Nat.cast_succ]
      exact h.1 ⟨n+1,rfl⟩))
  exact (sub_lt_self s zero_lt_one).not_le lower

/-- B128. Between an endpoint and its extension every point extends that endpoint. -/
theorem negate_prior {x y : Surreal.{u}} (p : Prior x y) : Prior (-x) (-y) := by
  have bound (z) (h : x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x) : length x ≤ length z := by
    have a := (canonical_presents x).1
    have b := canonical_interval.mpr p.1
    apply (canonical_presents x).2
    rcases h with h|h
    · exact ⟨fun _ e => (a.1 _ e).trans_le h.1, fun _ e => h.2.trans_lt (b.2 _ e)⟩
    · exact ⟨fun _ e => (b.1 _ e).trans_le h.1, fun _ e => h.2.trans_lt (a.2 _ e)⟩
  refine ⟨min_prefix ?_,mt neg_inj.mp p.2⟩
  rcases le_total x y with l|l
  · refine Or.inr ⟨neg_le_neg l,le_rfl,?_⟩
    intro t a b
    rw [length_neg,← length_neg t]
    exact bound (-t) (.inl ⟨le_neg.mpr b,neg_le.mp a⟩)
  · refine Or.inl ⟨le_rfl,neg_le_neg l,?_⟩
    intro t a b
    rw [length_neg,← length_neg t]
    exact bound (-t) (.inr ⟨le_neg.mpr b,neg_le.mp a⟩)
end Dissertation.CutReview
