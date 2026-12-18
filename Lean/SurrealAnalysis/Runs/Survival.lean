import SurrealAnalysis.Runs.Deletion

/-! A retained exponent sign is visible at the corresponding scale.
A deleted sign cannot occur at that scale anywhere beyond the head. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {d e : Scale.{u}} {i : Ordinal.{u}}

def Between (x : Surreal.{u}) (e : Scale.{u}) (y : Surreal.{u}) :=
  (word (head x e)).Prefix (word y) ∧ (word y).Prefix (word (e.strict.trunc x))

def At (x : Surreal.{u}) (e d : Scale.{u}) (y : Surreal.{u}) :=
  Between x e y ∧ d.weak.mem (y-head x e) ∧ Dom d.val (y-head x e)

def signAt (x : Surreal.{u}) (e : Scale.{u}) (i : Ordinal.{u}) :=
  if 0 < term x e then e.exponent.sym i else 2 - e.exponent.sym i

theorem signs_between (g : Between x e y) (l : head x e ≠ y)
    (a : y ≠ e.strict.trunc x) :
    length (head x e) < length y ∧ length y < length (e.strict.trunc x) ∧
    (word x).sym (length y) = if y < e.strict.trunc x then 2 else 0 := by
  have u : length y < length (e.strict.trunc x) :=
    lt_of_le_of_ne g.2.1 (fun r => a (prefix_unique g.2 ⟨le_rfl,fun _ _ => rfl⟩ r))
  refine ⟨lt_of_le_of_ne g.1.1 (fun r => l (prefix_unique g.1 ⟨le_rfl,fun _ _ => rfl⟩ r)),u,?_⟩
  have p := e.strict.trunc_prefix x
  have q := chain_prefix g.2 p
  split
  next h => exact visible q (prefix_lt g.2 p h)
  next h => exact hidden q (prefix_gt g.2 p (lt_of_le_of_ne (le_of_not_gt h) a.symm))

theorem sign_of_scale (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (g : At x e d y) :
    length (head x e) < length y ∧ length y < length (e.strict.trunc x) ∧
    (word x).sym (length y) = signAt x e i := by
  obtain ⟨p,l,r⟩ := g
  have ne : head x e ≠ y := by
    rintro eq
    rw [eq,sub_self] at r
    exact d.strict.zero r
  have a : y ≠ e.strict.trunc x := by
    intro eq
    rw [eq,← finish,add_sub_cancel_left] at l r
    have u := unique (Dom.trans r (size_of_term x e)) ((term_dom h).trans l)
    subst d
    exact (lt_irrefl _ (original b hi).2)
  obtain ⟨j,k,t⟩ := signs_between p ne a
  refine ⟨j,k,t.trans ?_⟩
  have sg : head x e < y ↔ 0 < term x e := by
    constructor
    · intro z
      have v := prefix_lt p.1 p.2 z
      rw [← finish] at v; exact (lt_add_iff_pos_right _).mp v
    · intro z
      by_contra! v
      have w := prefix_gt p.1 p.2 (lt_of_le_of_ne v ne.symm)
      rw [← finish] at w; linarith
  have m : e.exponent.sym i = 0 ∨ e.exponent.sym i = 2 := by
    rw [Word.sym,if_pos hi]
    split <;> simp
  rw [← finish, signAt]
  have ab : |term x e| < |y-head x e| ↔ e.exponent.sym i = 0 := by
    constructor
    · intro w
      rcases m with u|u
      · exact u
      have ed := exponent_compare.mp (show Word.Below d.exponent e.exponent from
        ⟨i,b.2,by rw [Word.end_at b.1,u]; decide⟩)
      exact (smaller ed ((term_dom h).trans ((Dom.of_le w.le).trans l))).elim
    · intro u
      exact lt_of_not_ge (fun v => smaller (exponent_compare.mp (Word.minus_lt b u))
        (r.trans ((Dom.of_le v).trans (size_of_term x e))))
  have eq : |term x e| ≠ |y-head x e| := by
    intro v
    have de := unique (r.trans ((Dom.of_le v.ge).trans (size_of_term x e)))
      ((term_dom h).trans ((Dom.of_le v.le).trans l))
    subst d
    exact (lt_irrefl _ (original b hi).2)
  by_cases z : 0 < term x e
  · have v := sg.mpr z
    rw [abs_of_pos z,abs_of_pos (sub_pos.mpr v)] at ab eq
    rw [if_pos z]
    rcases m with u|u
    · rw [if_neg (by linarith only [ab.mpr u]),u]
    · have v := mt ab.mp (show e.exponent.sym i ≠ 0 by rw [u]; decide)
      rw [if_pos (by linarith only [lt_of_le_of_ne (le_of_not_gt v) eq.symm]),u]
  · have v := le_of_not_gt (mt sg.mp z)
    rw [abs_of_nonpos (le_of_not_gt z),abs_of_nonpos (sub_nonpos.mpr v)] at ab eq
    rw [if_neg z]
    rcases m with u|u
    · rw [if_pos (by linarith only [ab.mpr u]),u]
    · have v := mt ab.mp (show e.exponent.sym i ≠ 0 by rw [u]; decide)
      rw [if_neg (by linarith only [lt_of_le_of_ne (le_of_not_gt v) eq.symm]),u]

theorem witness (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (k : keepSign x e i) :
    ∃ n, Between x e (head x e + orient (term x e) (d.part n)) := by
  by_cases g : ∀ f, earlier x e f → d.val < f.val
  · refine ⟨0,?_⟩
    rw [part_zero]
    exact point_inside h b hi g
  have lt : e.val < d.val := by
    by_contra! u
    exact g fun f hf => u.trans_lt hf.2
  obtain ⟨p,c⟩ := ((keep_minus b (Word.lt_branch b (exponent_lt lt))).mp k).resolve_left g
  rcases lt_or_gt_of_ne (show term x e ≠ 0 from h) with l|l
  · obtain ⟨n,u,v⟩ := boundary_negative h p c b hi l
    exact ⟨n,by rw [orient,if_neg (not_lt.mpr l.le),← sub_eq_add_neg]; exact ⟨u,v⟩⟩
  · obtain ⟨n,u,v⟩ := boundary_positive h p c b hi l
    exact ⟨n,by rw [orient,if_pos l]; exact ⟨u,v⟩⟩

theorem survives_iff (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len) :
    keepSign x e i ↔ ∃ y, At x e d y := by
  constructor
  · intro k
    obtain ⟨n,w⟩ := witness h b hi k
    refine ⟨_,w,?_⟩
    rw [add_sub_cancel_left,orient]
    split
    · exact ⟨d.small_part n,d.part_dom n⟩
    · exact ⟨d.weak.neg (d.small_part _),(d.part_dom n).trans (Dom.of_le (abs_neg _).ge)⟩
  · rintro ⟨y,g,_,a⟩
    exact by_contra fun k => deleted h b hi k g.1 a

end Dissertation.B045.Scale
