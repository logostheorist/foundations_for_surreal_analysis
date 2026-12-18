import SurrealAnalysis.Runs.CoefficientPath

/-! Coefficient tails in the actual address. In the nondyadic case
finite monochromatic paths reach cofinally many signs of both kinds. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length)
namespace Scale
variable {d e : Scale.{u}} {x y z t : Surreal.{u}} {n : ℕ}

theorem integer_grid_path (d : Scale.{u}) (n : ℕ) (k : ℤ) (h : k*d.part n ≠ 0) :
    Path (orient (k*d.part n) d.val) (k*d.part n) := by
  cases k with
  | ofNat m =>
    have l : 0 < m := Nat.pos_of_ne_zero (fun a => h (by simp [a]))
    simp only [Int.ofNat_eq_coe,Int.cast_natCast,orient,
      if_pos (mul_pos (Nat.cast_pos.mpr l) (d.part_pos n))]
    exact d.positive_path n m l
  | negSucc m =>
    have l : 0 < ((m+1:ℕ):Surreal.{u})*d.part n :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (d.part_pos n)
    have u : (Int.negSucc m:Surreal.{u}) * d.part n = -(((m+1:ℕ):Surreal.{u})*d.part n) := by
      simp [Int.cast_negSucc,add_mul]
    rw [u,orient,if_neg (not_lt.mpr (neg_nonpos.mpr l.le))]
    exact (d.positive_path n (m+1) (Nat.succ_pos _)).neg

theorem At.after (h : e ∈ active x) (a : At x e e y) (b : Between x e z)
    (l : (word y).Prefix (word z)) : At x e e z := by
  have ne : z ≠ head x e := by
    rintro eq
    rw [eq] at l
    exact a.nonzero (sub_eq_zero.mpr (prefix_unique l ⟨le_rfl,fun _ _ => rfl⟩
      (l.1.antisymm a.1.1.1)))
  obtain ⟨d,u,v⟩ := exists_scale (sub_ne_zero.mpr ne)
  have g : At x e d z := ⟨b,u,v⟩
  by_cases eq : d = e
  · exact eq ▸ g
  obtain ⟨i,hi,c,_⟩ := encountered h g eq
  exact (lt_asymm (At.ancestor h a g l.1 (Ne.symm eq)).2 (original c hi).2).elim

def unitPoint (x : Surreal.{u}) (e : Scale.{u}) := head x e + orient (term x e) e.val

theorem unit_at (h : e ∈ active x) : At x e e (unitPoint x e) := by
  have r := e.simplest (abs_pos.mpr h) ((Dom.of_le (abs_abs _).le).trans (size_of_term x e))
    ((term_dom h).trans (Dom.of_le (abs_abs _).ge))
  have p := e.weak.simple x
  have g : (word (orient (term x e) e.val)).Prefix (word (term x e)) := by
    rw [orient]
    split
    next u => rwa [abs_of_pos u] at r
    next u =>
      rw [abs_of_nonpos (le_of_not_gt u)] at r
      simpa only [neg_neg] using reverse_prefix r
  have l : |orient (term x e) e.val| = |e.val| := by unfold orient; split <;> simp
  have m := Dom.of_le l.le
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply e.weak.initial p
    rw [unitPoint,head,sub_add_cancel_left]
    exact e.weak.neg m
  · rw [← finish]
    exact Ball.translate p m (size_of_term _ _) g
  · rw [unitPoint,add_sub_cancel_left]
    exact ⟨m,Dom.of_le l.ge⟩

theorem scale_path (h : e ∈ active x)
    (w : Path (orient (term x e) e.val) t)
    (v : e.weak.mem t) (g : (word t).Prefix (word (term x e))) :
    Path (unitPoint x e) (head x e+t) := by
  have hp : e.weak.Simple (head x e) := e.weak.simple _
  have all (s : Surreal.{u}) (a : (word (orient (term x e) e.val)).Prefix (word s))
      (b : (word s).Prefix (word (term x e))) : e.weak.mem s := by
    have hw : head (term x e) e = 0 := e.weak.trunc_zero (size_of_term _ _)
    have hs := e.strict.same (pure x e)
    have eq : term (term x e) e = term x e := by
      rw [term,hs,e.weak.trunc_zero (size_of_term x e),sub_zero]
    have ne : e ∈ active (term x e) := show term (term x e) e ≠ 0 by rw [eq]; exact h
    have u := unit_at ne
    have k : (word (unitPoint (term x e) e)).Prefix (word s) := by
      rw [unitPoint,eq,hw,zero_add]; exact a
    have f := (At.after ne u ⟨chain_prefix u.1.1 k,by rw [hs]; exact b⟩ k).2.1
    rwa [hw,sub_zero] at f
  induction w with
  | initial => exact .initial
  | @step a b path solid ih =>
    have pa := chain_prefix solid.1 g
    have sm := all a path.prefix pa
    have f := ih sm pa
    refine .step f ⟨Ball.translate hp sm v solid.1,fun eq => solid.2.1 (add_left_cancel eq),?_⟩
    intro y u l
    have p := chain_prefix f.prefix u
    have q := chain_prefix l (Ball.translate hp v (size_of_term _ _) g)
    have ar := At.after h (unit_at h) ⟨chain_prefix (unit_at h).1.1 p,by rw [← finish]; exact q⟩ p
    have s := ar.2.1
    have r := solid.2.2 (y-head x e) (Ball.reflect hp sm s (by rw [add_sub_cancel]; exact u))
      (Ball.reflect hp s v (by rw [add_sub_cancel]; exact l))
    constructor
    · intro lt
      linarith only [r.1 (lt_of_add_lt_add_left lt)]
    · intro lt
      linarith only [r.2 (lt_of_add_lt_add_left lt)]

theorem dyadic_tail (h : e ∈ active x) (c : dyadic (coeff x e)) :
    Path (unitPoint x e) (e.strict.trunc x) := by
  obtain ⟨n,k,g⟩ := c
  have u := (grid x e n k).mpr g
  rw [← finish]
  apply scale_path h _ (size_of_term _ _) ⟨le_rfl,fun _ _ => rfl⟩
  rw [u]
  exact e.integer_grid_path n k (u ▸ h)

end Scale
end Dissertation.B045
