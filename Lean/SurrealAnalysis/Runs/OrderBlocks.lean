import SurrealAnalysis.Runs.Ancestry

/-! Order and convexity of the exponent stretches. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length)
namespace Address
variable {p r t : Surreal.{u}}

theorem reflect_larger (a : (word p).Prefix (word (p+r)))
    (b : (word (p+r)).Prefix (word (p+t))) (h : |t| < |r|) :
    (word |r|).Prefix (word |t|) := by
  have ne := (abs_pos.mp ((abs_nonneg t).trans_lt h))
  have sg := same_side a b ne
  rcases lt_or_gt_of_ne ne with l|l
  · have v := le_of_not_gt (mt sg.mpr (not_lt.mpr l.le))
    rw [abs_of_neg l,abs_of_nonpos v] at h ⊢
    apply reflect_upper (p := -p) _ _ (neg_nonneg.mpr v) h.le
    · simpa only [neg_add] using reverse_prefix a
    · simpa only [neg_add] using reverse_prefix b
  · rw [abs_of_pos l,abs_of_pos (sg.mp l)] at h ⊢
    exact reflect_upper a b (sg.mp l).le h.le
end Address
namespace Scale
variable {d e f : Scale.{u}} {x y z : Surreal.{u}} {i j : Ordinal.{u}}

theorem At.nonzero (g : At x e d y) : y-head x e ≠ 0 := by
  intro eq
  have s := g.2.2
  rw [eq] at s
  exact d.strict.zero s

theorem At.initial (g : At x e d y) : (word d.val).Prefix (word |y-head x e|) :=
  d.simplest (abs_pos.mpr g.nonzero) ((Dom.of_le (abs_abs _).le).trans g.2.1)
    (g.2.2.trans (Dom.of_le (abs_abs _).ge))

theorem At.cut (h : e ∈ active x) (g : At x e d y) (l : e.val < d.val) :
    head x e = d.strict.trunc x := by
  obtain ⟨i,_,b,k⟩ := encountered h g (fun v => l.ne (congrArg val v.symm))
  have m := Word.lt_branch b (exponent_lt l)
  rcases (keep_minus b m).mp k with a|⟨p,_⟩
  · have hs : d.weak.Simple (head x e) := gap_iff.mp a
    exact (d.strict.unique (fun _ v => hs _ (d.incl _ v))
      (nest l _ (e.weak.close x))).symm
  · exact previous_head p

theorem At.ancestor (h : e ∈ active x) (a : At x e d y) (b : At x e f z)
    (l : length y ≤ length z) (ne : d ≠ f) :
    (word d.val).Prefix (word f.val) ∧ length d.val < length f.val := by
  have u := common_prefix a.1.2 b.1.2 l
  have v : (word (head x e)).Prefix (word (head x e + (y-head x e))) := by
    rw [add_sub_cancel]; exact a.1.1
  have w : (word (head x e + (y-head x e))).Prefix (word (head x e + (z-head x e))) := by
    rw [add_sub_cancel,add_sub_cancel]; exact u
  suffices t : (word d.val).Prefix (word |z-head x e|) by
    exact no_foreign t (abs_pos.mpr b.nonzero) ((Dom.of_le (abs_abs _).le).trans b.2.1)
      (b.2.2.trans (Dom.of_le (abs_abs _).ge)) ne
  rcases lt_or_ge f.val d.val with r|r
  · have lt : |z-head x e| < |y-head x e| :=
      lt_of_not_ge fun g => smaller r (a.2.2.trans ((Dom.of_le g).trans b.2.1))
    exact chain_prefix a.initial (reflect_larger v w lt)
  have df := lt_of_le_of_ne r (fun g => ne (ext_val g))
  rcases le_or_gt f.val e.val with fe|fe
  · have sm : e.weak.mem (z-head x e) := Dom.trans b.2.1 (Dom.of_le (by
      rw [abs_of_pos f.pos,abs_of_pos e.pos]; exact fe))
    exact chain_prefix a.initial (reflect_magnitude (e.weak.simple x) sm v w a.nonzero)
  have eq := At.cut h b fe
  have p := chain_prefix a.initial (displacement a.1 (sub_ne_zero.mp a.nonzero))
  have q := chain_prefix b.initial (displacement b.1 (sub_ne_zero.mp b.nonzero))
  rcases lt_or_ge (length d.val) (length f.val) with g|g
  · exact chain_prefix (common_prefix p q g.le) b.initial
  have k := chain_prefix (common_prefix q p g) a.initial
  have t := after_smaller (x := x) a.nonzero (nest df _ a.2.1) k
    (y := z) (by rw [← eq,add_sub_cancel]; exact u)
  rw [← eq] at t
  exact (t b.2.2).elim

theorem ordered_stretches (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (c : f.exponent.branch e.exponent j)
    (a : At x e d y) (g : At x e f z) (l : i < j) : length y < length z := by
  by_contra! u
  have ne : f ≠ d := fun eq => l.ne (b.1.symm.trans ((congrArg
    (fun t : Scale => t.exponent.len) eq.symm).trans c.1))
  obtain ⟨p,q⟩ := At.ancestor h g a u ne
  obtain ⟨r,lt,m⟩ := branch_of_prefix p q
  exact (not_lt_of_ge l.le) (c.1.symm.trans_lt (m.1.trans_lt (lt.trans_eq b.1)))

end Scale
end Dissertation.B045
