import SurrealAnalysis.Packing.ScaleWeights
/-! Split actual days into displacements at most of the term's scale
and displacements at a larger ancestor scale. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y z t : Surreal.{u}} {d e f : Scale.{u}} {i j c : O.{u}}

def full (x : Surreal) : Row := fun e => span (head x e) (e.strict.trunc x)
def body (x : Surreal) : Row := fun e i => e ∈ active x ∧ ∃ y,
  Between x e y ∧ length y = i ∧ i < length (e.strict.trunc x) ∧ e.weak.mem (y-head x e)
def high (x : Surreal) : Row := fun d i => ∃ e ∈ active x, ∃ y, e.val < d.val ∧
  At x e d y ∧ length y = i

theorem fullSorted (x : Surreal) : Sorted (length x) (full x) :=
  fun l _ _ a b => a.2.trans_le ((Scale.ordered l x).trans b.1)

theorem bodyFull (h : body x d i) : full x d i := by
  obtain ⟨_,y,b,rfl,l,_⟩ := h
  exact ⟨b.1.1,l⟩

theorem bodySorted (x : Surreal) : Sorted (length x) (body x) :=
  fun l u v a b => fullSorted x l u v (bodyFull a) (bodyFull b)

theorem daySplit (hi : i < length x) : (∃ e, body x e i) ∨ (∃ d, high x d i) := by
  obtain ⟨e,h,_⟩ := coverage x hi
  obtain ⟨y,r,p⟩ := day _ h.2.le
  have b : Between x e y := ⟨common_prefix (term_prefix e x) p (h.1.trans_eq r.symm),p⟩
  by_cases m : e.weak.mem (y-head x e)
  · exact .inl ⟨e,h.active,y,b,r,h.2,m⟩
  obtain ⟨d,u,v⟩ := exists_scale (show y-head x e ≠ 0 from fun l => m (l ▸ e.weak.zero))
  exact .inr ⟨d,e,h.active,y,lt_of_not_ge (fun l => m (u.trans (posDom d.pos.le l))),⟨b,u,v⟩,r⟩

theorem highUp (a : e ∈ active x) (h : At x e d y) (l : e.val < d.val) : Up e d := by
  obtain ⟨i,u,b,_⟩ := encountered a h (fun q => l.ne (congrArg val q.symm))
  exact ⟨(original b u).1,l.le⟩

theorem highSorted (x : Surreal) : Sorted (length x) (high x) := by
  rintro d f _ _ lt _ _ ⟨e,a,y,l,h,rfl⟩ ⟨g,b,z,m,k,rfl⟩
  by_contra! bad
  have eg : e = g := by
    rcases lt_trichotomy e.val g.val with p|p|p
    · have eq := At.cut a h l
      have f' : g.val < d.val := m.trans lt
      have j := Scale.ordered f' x
      have v : length (head x e) ≤ length (head x g) := by rw [eq]; exact j
      exact False.elim ((grows b).not_le ((Scale.ordered p x).trans v))
    · exact ext_val p
    · have q := shorter h.1.2 (fun eq => by
        have w := h.2.2
        rw [eq] at w
        exact smaller l (w.trans (size_of_term _ _)))
      exact False.elim (q.not_le ((Scale.ordered p x).trans (k.1.1.1.trans bad)))
  subst g
  have q := At.ancestor a k h bad (fun eq => lt.ne (congrArg val eq))
  have t := prefix_lt q.1 (highUp a h l).1 lt
  exact t.asymm m

theorem highUnique (a : e ∈ active x) (h : At x e d y) (l : e.val < d.val)
    (b : f ∈ active x) (k : At x f d z) (m : f.val < d.val) : e = f := by
  have s := (At.cut a h l).trans (At.cut b k m).symm
  rcases lt_trichotomy e.val f.val with p|p|p
  · exact False.elim ((grows b).not_le ((Scale.ordered p x).trans_eq (congrArg length s)))
  · exact ext_val p
  exact False.elim ((grows a).not_le ((Scale.ordered p x).trans_eq (congrArg length s.symm)))

theorem zeroPre (x : Surreal) : (0:Surreal) ≼ x := by
  apply min_prefix
  rcases le_total 0 x with h|h
  · exact .inl ⟨le_rfl,h,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩
  exact .inr ⟨h,le_rfl,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩

theorem disp (p : Between x e y) : |y-head x e| ≼ |term x e| := by
  by_cases eq : y = head x e
  · rw [eq,_root_.sub_self,abs_zero]; exact zeroPre _
  exact displacement p eq

theorem disp_lt (p : Between x e y) (q : Between x e z) (l : length y < length z)
    (h : (e.weak.mem (y-head x e) ∧ e.weak.mem (z-head x e)) ∨
      (¬e.weak.mem (y-head x e) ∧ ¬e.weak.mem (z-head x e))) :
    length |y-head x e| < length |z-head x e| := by
  have yz := common_prefix p.2 q.2 l.le
  let u := y-head x e
  let v := z-head x e
  have a : head x e ≼ (head x e+u) := by rw [show head x e+u = y from _root_.add_sub_cancel _ _]; exact p.1
  have b : (head x e+u) ≼ (head x e+v) := by
    unfold u v
    rw [_root_.add_sub_cancel,_root_.add_sub_cancel]
    exact yz
  have k : u ≠ v := fun r => l.ne (congrArg length (show y = z by unfold u v at r; linarith))
  have m : |u| ≠ |v| := by
    intro r
    rcases abs_eq_abs.mp r with r|r
    · exact k r
    have w : u ≠ 0 := by intro f; exact k (by rw [f] at r; simp_all)
    have s := same_side a b w
    rcases lt_or_gt_of_ne w with t|t
    · exact t.asymm (s.mpr (by linarith))
    · exact (s.mp t).not_le (by linarith)
  apply shorter _ m
  rcases h with ⟨_,r⟩|⟨r,_⟩
  · by_cases w : u = 0
    · change |u| ≼ |v|
      rw [w,abs_zero]; exact zeroPre _
    exact reflect_magnitude (e.weak.simple x) r a b w
  have large : |term x e| < |u| := lt_of_not_ge fun t => r (e.weak.smaller t (size_of_term _ _))
  apply reflect_larger a b
  by_contra! ne
  have lt := ne.lt_of_ne m
  have pp : (head x e+v) ≼ (head x e + term x e) := by
    unfold v
    rw [_root_.add_sub_cancel,finish]; exact q.2
  have w : u ≠ 0 := fun eq => r (by change e.weak.mem u; rw [eq]; exact e.weak.zero)
  have s := same_side a b w
  rw [abs_lt] at large
  rcases lt_or_gt_of_ne w with p|p
  · have f := le_of_not_gt (mt s.mpr (not_lt.mpr p.le))
    rw [abs_of_neg p,abs_of_nonpos f] at lt
    rw [abs_of_neg p] at large
    linarith [prefix_gt b pp (add_lt_add_left (show v < u by linarith) (head x e))]
  have f := s.mp p
  rw [abs_of_pos p,abs_of_pos f] at lt
  rw [abs_of_pos p] at large
  linarith [prefix_lt b pp (add_lt_add_left lt (head x e))]

end Dissertation.B052
