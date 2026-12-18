import SurrealAnalysis.Runs.Coverage

/-! The run-level form of the normal-form sign expansion.
For each term there is one initial sign, a nonempty constant interval
for each retained exponent sign (in order), and the coefficient path.
No formula for the ordinal lengths of constant intervals is used. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {d e : Scale.{u}} {i j k l : Ordinal.{u}}

theorem starts (h : e ∈ active x) :
    length (head x e) < length (unitPoint x e) ∧
    (word x).sym (length (head x e)) = if 0 < term x e then 2 else 0 := by
  have g := unit_at h
  have a := term_prefix e x
  have b := e.strict.trunc_prefix x
  have p := chain_prefix a b
  refine ⟨lt_of_le_of_ne g.1.1.1 (fun eq => g.nonzero (sub_eq_zero.mpr
    (prefix_unique g.1.1 ⟨le_rfl,fun _ _ => rfl⟩ eq).symm)),?_⟩
  split
  next u =>
    apply visible p
    exact prefix_lt a b (by rw [← finish]; exact lt_add_of_pos_right _ u)
  next u =>
    apply hidden p
    have lt : term x e < 0 := lt_of_le_of_ne (le_of_not_gt u) h
    exact prefix_gt a b (by rw [← finish]; exact add_lt_of_neg_right _ lt)

theorem At.unit (g : At x e e y) :
    (word (unitPoint x e)).Prefix (word y) := by
  have s := g.initial
  have h := same_side (p := head x e) (r := y-head x e) (t := term x e)
    (by rw [add_sub_cancel]; exact g.1.1) (by rw [add_sub_cancel,finish]; exact g.1.2) g.nonzero
  have p : (word (orient (term x e) e.val)).Prefix (word (y-head x e)) := by
    unfold orient
    split
    next a => rwa [abs_of_pos (h.mpr a)] at s
    next a =>
      rw [abs_of_nonpos (le_of_not_gt (mt h.mp a))] at s
      simpa only [neg_neg] using reverse_prefix s
  have m : e.weak.mem (orient (term x e) e.val) := by
    unfold orient
    split
    · exact Dom.refl _
    · exact e.weak.neg (Dom.refl _)
  have u := Ball.translate (show e.weak.Simple (head x e) from e.weak.simple x) m g.2.1 p
  rwa [add_sub_cancel] at u

def Block (x : Surreal.{u}) (e : Scale.{u}) (j k : Ordinal.{u}) :=
  ∃ (d : Scale.{u}) (y : Surreal.{u}), At x e d y ∧ length y = k ∧
    d.exponent.branch e.exponent (e.exponent.atPos (keepSign x e) j)

theorem block_exists (h : e ∈ active x) (u : j < (reduced x e).len) :
    ∃ k, Block x e j k := by
  have f := (Word.rank_iff _ _ _ _).mp u
  obtain ⟨d,b,_⟩ := has_branch e f
  obtain ⟨y,s⟩ := (survives_iff h b f).mp (Word.member _ _ _ f)
  exact ⟨_,d,y,s,rfl,b⟩

theorem block_sign (h : e ∈ active x) (u : j < (reduced x e).len)
    (b : Block x e j k) :
    length (head x e) < k ∧ k < length (unitPoint x e) ∧
    (word x).sym k = if 0 < term x e then (reduced x e).sym j
                         else 2 - (reduced x e).sym j := by
  obtain ⟨d,y,t,rfl,r⟩ := b
  have f := (Word.rank_iff _ _ _ _).mp u
  obtain ⟨a,_,s⟩ := sign_of_scale h r f t
  refine ⟨a,?_,by rw [reduced,Word.sym_keep]; exact s⟩
  by_contra! g
  have q := (original r f).2
  have ne : e ≠ d := fun eq => q.ne (congrArg (fun u : Scale => length u.val) eq.symm)
  exact lt_asymm (At.ancestor h (unit_at h) t g ne).2 q

theorem block_order (h : e ∈ active x) (u : i < j) (a : Block x e i k) (b : Block x e j l) :
    k < l := by
  obtain ⟨d,y,r,rfl,v⟩ := a
  obtain ⟨f,z,s,rfl,w⟩ := b
  exact ordered_stretches h v w r s (Word.increasing _ _ u)

theorem block_cover (h : e ∈ active x)
    (l : length (head x e) < k) (r : k < length (unitPoint x e)) :
    ∃! j, j < (reduced x e).len ∧ Block x e j k := by
  obtain ⟨y,rfl,a⟩ := day _ r.le
  have v := unit_at h
  have u := common_prefix v.1.1 a l.le
  obtain ⟨d,p,q⟩ := exists_scale (show y - head x e ≠ 0 from sub_ne_zero.mpr
    (fun t => l.ne (congrArg length t.symm)))
  have g : At x e d y := ⟨⟨u,chain_prefix a v.1.2⟩,p,q⟩
  have ne : d ≠ e := by
    rintro de
    subst d
    exact (not_le_of_gt r) g.unit.1
  obtain ⟨i,t,b,s⟩ := encountered h g ne
  let j := e.exponent.rank (keepSign x e) i
  have hb : Block x e j (length y) := by
    refine ⟨d,y,g,rfl,?_⟩
    rw [show e.exponent.atPos (keepSign x e) j = i from Word.at_rank _ _ (fun _ => s)]
    exact b
  refine ⟨j,⟨(keep_actual s t).1,hb⟩,?_⟩
  intro n v
  rcases lt_trichotomy n j with f|f|f
  · exact (lt_irrefl _ (block_order h f v.2 hb)).elim
  · exact f
  · exact (lt_irrefl _ (block_order h f hb v.2)).elim

structure SignExpansion (x : Surreal.{u}) (e : Scale.{u}) : Prop where
  first : length (head x e) < length (unitPoint x e) ∧
    (word x).sym (length (head x e)) = if 0 < term x e then 2 else 0
  unit : (word (unitPoint x e)).Prefix (word (e.strict.trunc x))
  nonempty : ∀ j < (reduced x e).len, ∃ k, Block x e j k
  constant : ∀ j < (reduced x e).len, ∀ k, Block x e j k →
    length (head x e) < k ∧ k < length (unitPoint x e) ∧
    (word x).sym k = if 0 < term x e then (reduced x e).sym j
                         else 2 - (reduced x e).sym j
  ordered : ∀ i j k l, i < j → Block x e i k → Block x e j l → k < l
  full : ∀ k, length (head x e) < k → k < length (unitPoint x e) →
    ∃! j, j < (reduced x e).len ∧ Block x e j k
  finite : dyadic (coeff x e) → Path (unitPoint x e) (e.strict.trunc x)
  infinite : ¬dyadic (coeff x e) → ∀ i < length (e.strict.trunc x),
    ∃ a b, Path (unitPoint x e) a ∧ Path (unitPoint x e) b ∧
      (word a).Prefix (word (e.strict.trunc x)) ∧ (word b).Prefix (word (e.strict.trunc x)) ∧
      a < e.strict.trunc x ∧ e.strict.trunc x < b ∧ i < length a ∧ i < length b

theorem expansion (h : e ∈ active x) : SignExpansion x e :=
  ⟨starts h,(unit_at h).1.2,fun _ => block_exists h,fun _ u _ => block_sign h u,
    fun _ _ _ _ => block_order h,fun _ => block_cover h,dyadic_tail h,fun c _ => nondyadic_tail h c⟩

theorem normal_form_signs (x : Surreal.{u}) :
    (∀ i < length x, ∃! e, covers x e i) ∧
    (∀ e ∈ active x, SignExpansion x e) :=
  ⟨fun _ => coverage x,fun _ => expansion⟩

end Dissertation.B045.Scale
