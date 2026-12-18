import SurrealAnalysis.NormalForms.NormalForm

/-! B049. Ordinals are embedded in the actual surreal quotient. -/
noncomputable section
universe u
namespace Dissertation.B049
open Ordinal Dissertation.B045
open Dissertation.B060 (length le_length length_ordinal)
open scoped NaturalOps
local notation "ι" => Ordinal.toSurreal

theorem emb_add (a b : Ordinal.{u}) : ι (a ♯ b) = ι a + ι b :=
  Quotient.sound (Ordinal.toPGame_nadd a b)
theorem emb_mul (a b : Ordinal.{u}) : ι (a ⨳ b) = ι a * ι b :=
  Quotient.sound (Ordinal.toPGame_nmul a b)
@[simp] theorem emb_zero : ι (0 : Ordinal.{u}) = 0 := by
  have h := emb_add (0 : Ordinal.{u}) 0
  rw [nadd_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))
theorem nonneg (a : Ordinal.{u}) : 0 ≤ ι a := by
  rw [← emb_zero]
  exact toSurreal.monotone (Ordinal.zero_le _)

def alpha (x : Surreal.{u}) := sInf {a : Ordinal.{u} | x ≤ ι a}
theorem major (x : Surreal.{u}) : x ≤ ι (alpha x) :=
  csInf_mem (s := {a : Ordinal.{u} | x ≤ ι a}) ⟨_,le_length x⟩
theorem least {x : Surreal.{u}} {a : Ordinal.{u}} (h : x ≤ ι a) : alpha x ≤ a :=
  csInf_le' (s := {a : Ordinal.{u} | x ≤ ι a}) h
theorem mono : Monotone alpha.{u} := fun _ _ h => least (h.trans (major _))
@[simp] theorem fixed (a : Ordinal.{u}) : alpha (ι a) = a :=
  le_antisymm (least le_rfl) (toSurreal.le_iff_le.mp (major _))
theorem alpha_add (x y : Surreal.{u}) : alpha (x+y) ≤ alpha x ♯ alpha y :=
  least (by rw [emb_add]; exact add_le_add (major x) (major y))

-- An ordinal truncation is the simplest member of a convex additive coset.
def Tr (x : Surreal.{u}) (a : Ordinal.{u}) := ∃ B : Ball.{u}, B.trunc x = ι a

theorem tr_le {x : Surreal.{u}} {a : Ordinal.{u}} (h : Tr x a) : a ≤ alpha x := by
  obtain ⟨B,e⟩ := h
  by_contra! l
  have t := B.close x
  rw [e] at t
  have s := B.simple x
  rw [e] at s
  have q := s _ (B.interval (B.symm t) (major x) (toSurreal.monotone l.le))
  rw [length_ordinal,length_ordinal] at q
  exact l.not_le q


theorem zero_tr (x : Surreal.{u}) : Tr x 0 := by
  let B : Ball.{u} := ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ _ => trivial⟩
  exact ⟨B,(B.trunc_zero (x := x) trivial).trans emb_zero.symm⟩


theorem simple_out {B : Ball.{u}} {d : Ordinal.{u}}
    (hd : ¬ B.mem (ι d)) (sm : ∀ j < d, B.mem (ι j)) : B.Simple (ι d) := by
  intro y hy
  rw [length_ordinal]
  by_contra! l
  apply hd
  by_cases h : 0 ≤ y
  · have m : B.mem y := B.smaller (by
      rw [abs_of_nonneg h,abs_of_nonneg (nonneg _)]
      exact le_length y) (sm _ l)
    simpa using B.sub m hy
  · exact B.smaller (by
      rw [abs_of_nonneg (nonneg _),abs_of_nonpos (sub_nonpos.mpr
        ((le_of_not_ge h).trans (nonneg _))),neg_sub]
      exact (le_sub_self_iff _).mpr (le_of_not_ge h)) hy

/-- Truncating an ordinal leaves an ordinal. -/
theorem ord_trunc (B : Ball.{u}) (i : Ordinal.{u}) :
    ∃ s, B.trunc (ι i) = ι s := by
  let t := B.trunc (ι i)
  have l : ι (length t) ≤ ι i := toSurreal.monotone
    ((B.shorter _).trans_eq (length_ordinal i))
  exact ⟨length t,(B.unique (B.simple _) (B.symm
    (B.trans (B.interval (B.close _) (le_length t) l) (B.symm (B.close _))))).symm.trans
      (B.unique (a := ι (length t)) (by
        intro y hy
        rw [length_ordinal]
        exact B.simple _ y (B.trans hy
          (B.trans (B.interval (B.close _) (le_length t) l) (B.symm (B.close _)))))
        (by rw [_root_.sub_self]; exact B.zero))⟩

/-- For an ordinal the least ordinal majorant of the discarded part stays in the ball.
If rounding the difference left the ball, write b = i ♯ d with i minimal.
Truncation then reduces the same difference to a smaller top index i. -/
theorem gap_mem (B : Ball.{u}) (b a : Ordinal.{u}) (e : B.trunc (ι b) = ι a) :
    B.mem (ι (alpha (ι b - ι a))) := by
  induction b using Ordinal.induction generalizing a with
  | h b ih =>
    have m := B.close (ι b)
    rw [e] at m
    let d := alpha (ι b - ι a)
    by_contra out
    have sm : B.Simple (ι d) := by
      apply simple_out out
      intro j hj
      have lt : ι j < ι b - ι a := lt_of_not_ge fun l => hj.not_le (least l)
      exact B.smaller (by
        rw [abs_of_nonneg (nonneg j),abs_sub_comm]
        exact lt.le.trans (le_abs_self _)) m
    have ab : a < b := by
      have l := B.shorter (ι b)
      rw [e,length_ordinal,length_ordinal] at l
      apply lt_of_le_of_ne l
      rintro rfl
      apply out
      rw [_root_.sub_self,show alpha (0 : Surreal.{u}) = 0 by simpa using fixed (0 : Ordinal.{u}),emb_zero]
      exact B.zero
    let S := {j : Ordinal.{u} | b ≤ j ♯ d}
    have ha : a ∈ S := by
      apply toSurreal.le_iff_le.mp
      rw [emb_add]
      exact sub_le_iff_le_add'.mp (major _)
    let i := sInf S
    have hi : i ≤ a := csInf_le' ha
    have eq : b = i ♯ d := by
      apply le_antisymm (csInf_mem (s := S) ⟨a,ha⟩)
      apply nadd_le_iff.mpr
      constructor
      · exact fun k hk => lt_of_not_ge fun l => hk.not_le (csInf_le' (s := S) l)
      · intro j hj
        apply toSurreal.lt_iff_lt.mp
        rw [emb_add]
        exact (add_le_add_right (toSurreal.monotone hi) _ |>.trans_lt
          (lt_sub_iff_add_lt'.mp (lt_of_not_ge fun l => hj.not_le (least l))))
    obtain ⟨s,hs⟩ := ord_trunc B i
    have val := congrArg (fun k => ι k) eq
    dsimp at val
    rw [emb_add] at val
    have u := e
    rw [val,B.trunc_add,hs,B.unique sm (by rw [_root_.sub_self]; exact B.zero)] at u
    apply out
    rw [val,← u,add_sub_add_right_eq_sub]
    exact ih i (hi.trans_lt ab) s hs

theorem nested {x : Surreal.{u}} {a b : Ordinal.{u}} {B : Ball.{u}}
    (e : B.trunc x = ι a) (hb : Tr x b) (l : a < b) :
    B.trunc (ι b) = ι a := by
  obtain ⟨C,f⟩ := hb
  have t := B.close x
  rw [e] at t
  have m := C.close x
  rw [f] at m
  rcases le_total |ι b - x| |ι a - x| with g | g
  · exact (B.trunc_eq (B.smaller g t)).trans e
  · have u := C.simple x
    rw [f] at u
    have q := u _ (C.trans (C.smaller g m) (C.symm m))
    rw [length_ordinal,length_ordinal] at q
    exact (l.not_le q).elim

theorem greatest (x : Surreal.{u}) : ∃ b, IsGreatest {a | Tr x a} b := by
  let S := {d : Ordinal.{u} | ∃ a b, Tr x a ∧ Tr x b ∧ a < b ∧ alpha (ι b - ι a) = d}
  by_cases h : S.Nonempty
  · obtain ⟨a,b,_ha,hb,l,eq⟩ := (csInf_mem h : sInf S ∈ S)
    refine ⟨b,hb,?_⟩
    intro c hc
    by_contra! g
    have q : sInf S ≤ alpha (ι c - ι b) := csInf_le' (s := S) ⟨b,c,hb,hc,g,rfl⟩
    obtain ⟨B,e⟩ := hb
    have m := gap_mem B c b (nested e hc g)
    have r := (major (ι b - ι a)).trans (toSurreal.monotone (eq.trans_le q))
    have u := B.simple x
    rw [e] at u
    have v := u (ι a) (B.smaller (by
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (toSurreal.strictMono l))]
      exact r.trans (le_abs_self _)) m)
    rw [length_ordinal,length_ordinal] at v
    exact l.not_le v
  · refine ⟨0,zero_tr x,?_⟩
    intro a ha
    exact le_of_not_gt fun g => h ⟨_,0,a,zero_tr x,ha,g,rfl⟩

def head (x : Surreal.{u}) := (greatest x).choose
theorem head_le (x : Surreal.{u}) : head x ≤ alpha x :=
  tr_le (greatest x).choose_spec.1
theorem le_head {x : Surreal.{u}} {a : Ordinal.{u}} (h : Tr x a) : a ≤ head x :=
  (greatest x).choose_spec.2 h

@[simp] theorem head_ord (a : Ordinal.{u}) : head (ι a) = a := by
  refine le_antisymm ((head_le _).trans_eq (fixed a)) (le_head ?_)
  let B : Ball.{u} := ⟨fun x => x = 0,rfl,by
    intro x y l hy
    rw [show y = 0 from hy,abs_zero] at l
    exact abs_nonpos_iff.mp l,by intro x y hx hy; simp [hx,hy]⟩
  exact ⟨B,sub_eq_zero.mp (B.close _)⟩

theorem interval {x y : Surreal.{u}} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (head x) (head y) ≤ max (alpha x) (alpha y) ∧
    max (alpha x) (alpha y) ≤ alpha (x+y) ∧ alpha (x+y) ≤ alpha x ♯ alpha y :=
  ⟨max_le_max (head_le _) (head_le _),
    max_le (mono (le_add_of_nonneg_right hy)) (mono (le_add_of_nonneg_left hx)),
    alpha_add x y⟩

theorem twice {x y : Surreal.{u}} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    head x ♯ head y ≤ alpha (x+y) ♯ alpha (x+y) := by
  have h := interval hx hy
  have l := max_le_iff.mp (h.1.trans h.2.1)
  exact nadd_le_nadd l.1 l.2

/-- Use the least ordinal above the entire Archimedean class of b. -/
theorem sharp (D : Ordinal.{u}) :
    ∃ x y : Surreal.{u}, 0 < x ∧ 0 < y ∧ alpha (x+y) ♯ D < head x ♯ head y := by
  let b := Order.succ D
  have db : D < b := Order.lt_succ _
  have pos : 0 < ι b := (nonneg D).trans_lt (toSurreal.strictMono db)
  let B : Ball.{u} := ⟨fun x => Dom x (ι b),Dom.zero _,
    fun l h => Dom.trans (Dom.of_le l) h,fun h k => Dom.add h k⟩
  let S := {a : Ordinal.{u} | ¬ B.mem (ι a)}
  obtain ⟨z,hz⟩ := Surreal.bddAbove_range_of_small (fun n : ℕ => (n : Surreal.{u}) * |ι b|)
  have ne : S.Nonempty := by
    refine ⟨alpha (z+1),?_⟩
    rintro ⟨n,hn⟩
    have g := (major (z+1)).trans ((le_abs_self _).trans (hn.trans (hz ⟨n,rfl⟩)))
    exact (lt_add_one z).not_le g
  let a := sInf S
  have out : ¬ B.mem (ι a) := csInf_mem ne
  have sa : B.Simple (ι a) := simple_out out fun j hj =>
    by_contra fun t => hj.not_le (csInf_le' (s := S) t)
  have lt : b < a := lt_of_not_ge fun l => out (Dom.of_le (by
    rw [abs_of_nonneg (nonneg _),abs_of_nonneg (nonneg _)]
    exact toSurreal.monotone l))
  have hh : a ≤ head (ι a - ι b) :=
    le_head ⟨B,B.unique sa (by rw [sub_sub_cancel]; exact Dom.refl _)⟩
  refine ⟨ι a - ι b,ι b,sub_pos.mpr (toSurreal.strictMono lt),pos,?_⟩
  rw [sub_add_cancel,fixed,head_ord]
  exact (nadd_lt_nadd_left db a).trans_le (nadd_le_nadd_right hh b)

theorem optimal (C D : Ordinal.{u})
    (h : ∀ x y : Surreal.{u}, 0 < x → 0 < y →
      head x ♯ head y ≤ (C ⨳ alpha (x+y)) ♯ D) : 2 ≤ C := by
  obtain ⟨x,y,hx,hy,g⟩ := sharp D
  have l := h x y hx hy
  by_contra! lt
  have one : C ≤ 1 := Order.le_of_lt_succ (show C < Order.succ 1 by rwa [Ordinal.succ_one])
  have q := nmul_le_nmul_right one (alpha (x+y))
  rw [one_nmul] at q
  exact g.not_le (l.trans (nadd_le_nadd_right q _))

theorem signed_failure (F : Surreal.{u} → Ordinal.{u}) :
    ∃ x y, F (x+y) < head x ♯ head y := by
  let a := Order.succ (F 0)
  refine ⟨ι a,-ι a,?_⟩
  rw [add_neg_cancel,head_ord]
  exact (Order.lt_succ _).trans_le le_self_nadd

def A (x : Surreal.{u}) := alpha |x|
def PAV (f : Surreal.{u} → Ordinal.{u}) :=
  (∀ x, f x = 0 ↔ x = 0) ∧
  (∀ x y, f (x*y) ≤ f x ⨳ f y) ∧ (∀ x y, f (x+y) ≤ f x ♯ f y)

theorem symm_eq (x : Surreal.{u}) : A x = max (alpha x) (alpha (-x)) := by
  unfold A
  rw [abs_eq_max_neg]
  exact mono.map_max

theorem pav : PAV A.{u} := by
  refine ⟨fun x => ⟨fun h => ?_,?_⟩,fun x y => least ?_,fun x y => ?_⟩
  · have l : |x| ≤ ι (A x) := major _
    rw [h,emb_zero] at l
    exact abs_nonpos_iff.mp l
  · rintro rfl
    simpa [A] using fixed (0 : Ordinal.{u})
  · rw [emb_mul,abs_mul]
    exact mul_le_mul (major _) (major _) (abs_nonneg _) (nonneg _)
  · exact (mono (abs_add x y)).trans (alpha_add _ _)

theorem minimal (f : Surreal.{u} → Ordinal.{u}) (h : ∀ x, |x| ≤ ι (f x)) :
    A ≤ f := fun x => least (h x)

theorem reverse (x y : Surreal.{u}) :
    alpha |ι (A x) - ι (A y)| ≤ A (x+y) ∧ A (x+y) ≤ A x ♯ A y := by
  refine ⟨least (abs_sub_le_iff.mpr ⟨?_,?_⟩),pav.2.2 x y⟩
  · apply sub_le_iff_le_add.mpr
    rw [← emb_add]
    apply toSurreal.monotone
    have h := pav.2.2 (x+y) (-y)
    rwa [add_neg_cancel_right,show A (-y) = A y by simp [A]] at h
  · apply sub_le_iff_le_add.mpr
    rw [← emb_add]
    apply toSurreal.monotone
    have h := pav.2.2 (x+y) (-x)
    rwa [add_comm x y,add_neg_cancel_right,show A (-x) = A x by simp [A],add_comm y x] at h

/-- The least majorant ends exactly the initial run of plus signs. -/
theorem initial_run (x : Surreal.{u}) :
    (∀ i < alpha x, Address.Plus x i) ∧ ¬ Address.Plus x (alpha x) := by
  constructor
  · intro i hi
    have lt : ι i < x := lt_of_not_ge fun l => hi.not_le (least l)
    refine ⟨ι i,lt,length_ordinal _,le_rfl,lt.le,?_⟩
    intro t ht _
    rw [length_ordinal]
    exact toSurreal.le_iff_le.mp (ht.trans (le_length _))
  · rintro ⟨t,lt,e,m⟩
    obtain ⟨z,hz,_,l⟩ := Address.earlier_between (lt.trans_le (major x))
      (e.trans (length_ordinal _).symm)
    have zx : z < x := lt_of_not_ge fun g =>
      (l.trans_eq e).not_le (least (g.trans (le_length z)))
    exact l.not_le (m.2.2 z hz.le zx.le)

/-- An ordinal coset truncation is either the whole number or a normal
form cut immediately before the leading scale of the remainder. -/
theorem cut_iff (x : Surreal.{u}) (a : Ordinal.{u}) :
    Tr x a ↔ x = ι a ∨ ∃ e : Scale.{u}, e.weak.trunc x = ι a := by
  constructor
  · rintro ⟨B,f⟩
    by_cases h : x = ι a
    · exact Or.inl h
    obtain ⟨e,he,le⟩ := Scale.exists_scale (sub_ne_zero.mpr h)
    have m := B.close x
    rw [f] at m
    have incl : ∀ z, e.weak.mem z → B.mem z := by
      intro z hz
      obtain ⟨n,hn⟩ := Dom.trans hz le
      have mul : B.mem ((n : Surreal.{u}) * (x - ι a)) := by
        clear hn
        induction n with
        | zero => simpa using B.zero
        | succ n ih =>
          rw [Nat.cast_succ,add_mul,one_mul]
          exact B.add ih (B.symm m)
      apply B.smaller _ mul
      rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0 : Surreal.{u}) ≤ n)]
    have s := B.simple x
    rw [f] at s
    exact Or.inr ⟨e,e.weak.unique (fun y hy => s y (incl _ hy)) (e.weak.symm he)⟩
  · rintro (rfl|⟨e,he⟩)
    · have t : Tr (ι a) (head (ι a)) := (greatest _).choose_spec.1
      rwa [head_ord] at t
    · exact ⟨e.weak,he⟩

/-- The cut is explicitly a prefix of the B045 coefficient list. -/
theorem head_spec (x : Surreal.{u}) :
    IsGreatest {a : Ordinal.{u} | x = ι a ∨ ∃ e : Scale.{u}, ∀ d : Scale.{u},
      Scale.coeff (ι a) d = if e.val < d.val then Scale.coeff x d else 0} (head x) := by
  have eq (a : Ordinal.{u}) : Tr x a ↔ x = ι a ∨ ∃ e : Scale.{u}, ∀ d : Scale.{u},
      Scale.coeff (ι a) d = if e.val < d.val then Scale.coeff x d else 0 := by
    rw [cut_iff]
    apply or_congr_right
    apply exists_congr
    intro e
    constructor
    · intro h d
      rw [← h,Scale.weak_coeff]
    · intro h
      exact Scale.coeff_injective (funext fun d => (Scale.weak_coeff x e d).trans (h d).symm)
  exact ⟨(eq _).mp (greatest x).choose_spec.1,fun a ha => le_head ((eq a).mpr ha)⟩

theorem certified :
    (∀ x y : Surreal.{u}, 0 ≤ x → 0 ≤ y →
      max (head x) (head y) ≤ max (alpha x) (alpha y) ∧
      max (alpha x) (alpha y) ≤ alpha (x+y) ∧ alpha (x+y) ≤ alpha x ♯ alpha y) ∧
    (∀ x y : Surreal.{u}, 0 ≤ x → 0 ≤ y →
      head x ♯ head y ≤ (2 : Ordinal.{u}) ⨳ alpha (x+y)) ∧
    (∀ C D : Ordinal.{u}, (∀ x y : Surreal.{u}, 0 < x → 0 < y →
      head x ♯ head y ≤ (C ⨳ alpha (x+y)) ♯ D) → 2 ≤ C) ∧
    PAV A.{u} ∧ (∀ f : Surreal.{u} → Ordinal.{u}, (∀ x, |x| ≤ ι (f x)) → A ≤ f) ∧
    (∀ x y : Surreal.{u}, alpha |ι (A x) - ι (A y)| ≤ A (x+y) ∧
      A (x+y) ≤ A x ♯ A y) := by
  refine ⟨fun _ _ => interval,?_,optimal,pav,minimal,reverse⟩
  intro x y hx hy
  rw [← Ordinal.succ_one,succ_nmul,one_nmul]
  exact twice hx hy

end Dissertation.B049
