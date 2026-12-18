import SurrealAnalysis.Runs.Confinement

/-! Necessity of the two deletions. An earlier, smaller term confines
all subsequent prefix displacements to the strict ball. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {x y p z t : Surreal.{u}} {d e : Scale.{u}} {i : Ordinal.{u}}

theorem gap_confines (q : 0 < z) (s : d.strict.mem z)
    (b : (word d.val).Prefix (word z)) (g : (word (p+z)).Prefix (word y))
    (n : ℕ) (a : Gap (d.part n - z) p) : d.strict.mem (y-p) := by
  have pref : (word p).Prefix (word (p+z)) := by
    apply a.to_prefix
    have h := tiny_part (d.strict.add s s) n
    rw [abs_of_pos (add_pos q q)] at h
    rw [add_sub_cancel_left,abs_of_pos q]; linarith
  have py := prefix_lt pref g (lt_add_of_pos_right p q)
  apply confined
  intro m
  have decrease (k : ℕ) : d.part (k+1) < d.part k := by
    linarith only [d.double_part k,d.part_pos (k+1)]
  have dec := strictAnti_nat_of_succ_lt decrease
  let j := max n m + 1
  have lt : d.part j < d.part n := dec (Nat.lt_succ_of_le (le_max_left _ _))
  have le : d.part j ≤ d.part m := (dec (Nat.lt_succ_of_le (le_max_right _ _))).le
  have M := part_interval b q s j
  have h : (word (p+d.part j)).Prefix (word (p+z)) := Gap.translate a
    ⟨M.1,le_rfl,fun _ u v => M.2.2 _ u (v.trans M.2.1)⟩ (by linarith)
  have l := tiny_part s j
  rw [abs_of_pos q] at l
  have u := prefix_gt h g (add_lt_add_left l _)
  rw [abs_of_pos (sub_pos.mpr py)]
  linarith

theorem after_smaller (q : z ≠ 0) (s : d.strict.mem z)
    (b : (word d.val).Prefix (word |z|))
    (g : (word (d.strict.trunc x+z)).Prefix (word y)) :
    d.strict.mem (y-d.strict.trunc x) := by
  have p := abs_pos.mpr q
  have u := d.strict.smaller (abs_abs z).le s
  by_cases c : dyadic (coeff x d)
  · obtain ⟨n,k,m⟩ := c
    have a := gap_grid x d n k b p u
    rw [← (grid x d n k).mpr m,finish] at a
    rcases lt_or_gt_of_ne q with l|l
    · rw [abs_of_neg l] at a b
      have r := reverse_prefix g
      rw [neg_add] at r
      have h := gap_confines (neg_pos.mpr l) (d.strict.neg s) b r n a.neg
      rw [neg_sub_neg] at h
      exact d.strict.symm h
    · rw [abs_of_pos l] at a b
      exact gap_confines l s b g n a
  · have h : (word (d.strict.trunc x)).Prefix (word (d.strict.trunc x+z)) :=
      d.strict.initial (d.strict.simple x) (by rw [sub_add_cancel_left]; exact d.strict.neg s)
    exact nondyadic_extension b p u c (chain_prefix h g)

theorem residual_small (lt : e.val < d.val) (x : Surreal.{u}) :
    d.strict.mem (head x e - d.strict.trunc x) :=
  d.strict.trans (nest lt _ (e.weak.close x)) (d.strict.symm (d.strict.close x))

theorem shared_extension (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (m : e.exponent.sym i = 0) (a : shared x e i)
    (g : (word (head x e)).Prefix (word y)) :
    d.strict.mem (y-head x e) := by
  have lt := exponent_compare.mp (Word.minus_lt b m)
  obtain ⟨f,⟨hf,ef⟩,fd⟩ := (rule_I b m).mp a
  let z := head x e - d.strict.trunc x
  have nz : z ≠ 0 := by
    intro t
    have r := congrArg (fun v => coeff v f) (sub_eq_zero.mp t)
    simp only [head,weak_coeff,strict_coeff,if_pos ef,if_neg (not_le.mpr fd)] at r
    exact (f.nonzero_iff.mpr hf) r
  have sm : d.strict.mem z := residual_small lt x
  have hs : e.weak.Simple z := by
    rw [show z = head x e + -d.strict.trunc x from sub_eq_add_neg _ _]
    exact e.weak.simple_sum (e.weak.simple x) (e.weak.simple_neg
      (fun _ l => d.strict.simple x _ (nest lt _ l)))
  have big : ¬ Dom z e.val := by
    intro u
    exact nz ((e.weak.same hs).symm.trans (e.weak.trunc_zero u))
  have l : e.val ≤ |z| := le_of_not_gt (fun t => big
    (Dom.of_le (by rw [abs_of_pos e.pos]; exact t.le)))
  have r : |z| ≤ d.val := by simpa using (tiny_part sm 0).le
  have h := interval_prefix l r (original b hi).1 ⟨le_rfl,fun _ _ => rfl⟩
  have w : d.strict.trunc x+z = head x e := add_sub_cancel _ _
  exact d.strict.trans (after_smaller nz sm h (by rwa [w])) (d.strict.symm sm)

theorem deleted (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (k : ¬ keepSign x e i) (g : (word (head x e)).Prefix (word y)) :
    d.strict.mem (y-head x e) := by
  by_contra bad
  apply k
  intro m
  refine ⟨fun a => bad (shared_extension b hi m a g),?_⟩
  intro a
  obtain ⟨p,c⟩ := (rule_II b).mp a
  have u := (sign_magnitude h (size_of_term x e) (term_dom h) b hi).1
  rw [previous_head p] at g bad
  exact bad (nondyadic_extension u (abs_pos.mpr h)
    (d.strict.smaller (abs_abs _).le (nest p.1.2 _ (size_of_term x e))) c g)

end Dissertation.B045.Scale
