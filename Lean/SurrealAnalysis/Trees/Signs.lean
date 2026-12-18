import SurrealAnalysis.Pairs.PairComplexity
import SurrealAnalysis.Ranks.VeblenRank

/-! A sign address on the actual quotient. At day i a plus means
a day-i number lies strictly below x with no earlier number between
it and x. This is the birthday description of a left prefix.
The least-birthday separator proves the lexicographic comparison law. -/
noncomputable section
namespace Dissertation.B045
open Ordinal SetTheory
open Dissertation.B060 (length length_eq_numericBirthday length_zero numericBirthdays)
universe u

namespace Address
variable {x y z : Surreal.{u}} {i : Ordinal.{u}}

theorem earlier_between (h : x < y) (he : length x = length y) :
    ∃ t, x < t ∧ t < y ∧ length t < length x := by
  obtain ⟨⟨a,oa⟩,rfl,ha⟩ := length_eq_numericBirthday x
  obtain ⟨⟨b,ob⟩,rfl,hb⟩ := length_eq_numericBirthday y
  change a < b at h
  rcases (PGame.lt_iff_exists_le oa ob).mp h with ⟨j,hj⟩ | ⟨j,hj⟩
  · let t := Surreal.mk (b.moveLeft j) (ob.moveLeft j)
    have hl : length t < length (Surreal.mk a oa) :=
      (csInf_le' (s := numericBirthdays t)
        ⟨⟨_,ob.moveLeft j⟩,rfl,rfl⟩).trans_lt
          ((PGame.birthday_moveLeft_lt j).trans_eq (hb.trans he.symm))
    exact ⟨t,lt_of_le_of_ne (Surreal.mk_le_mk.mpr hj) (fun e =>
      hl.ne (congrArg length e.symm)),Surreal.mk_moveLeft_lt_mk ob j,hl⟩
  · let t := Surreal.mk (a.moveRight j) (oa.moveRight j)
    have hl : length t < length (Surreal.mk a oa) :=
      (csInf_le' (s := numericBirthdays t)
        ⟨⟨_,oa.moveRight j⟩,rfl,rfl⟩).trans_lt
          ((PGame.birthday_moveRight_lt j).trans_eq ha)
    exact ⟨t,Surreal.mk_lt_mk_moveRight oa j,lt_of_le_of_ne (Surreal.mk_le_mk.mpr hj)
      (fun e => hl.ne ((congrArg length e).trans he.symm)),hl⟩

def Minimal (x y z : Surreal.{u}) : Prop :=
  x ≤ z ∧ z ≤ y ∧ ∀ t, x ≤ t → t ≤ y → length z ≤ length t

theorem separator (h : x ≤ y) : ∃ z, Minimal x y z := by
  let s := length '' Set.Icc x y
  have hn : s.Nonempty := ⟨_,x,⟨le_rfl,h⟩,rfl⟩
  obtain ⟨z,⟨h₁,h₂⟩,hz⟩ := csInf_mem hn
  exact ⟨z,h₁,h₂,fun t l r => hz.trans_le (csInf_le' (s := s) ⟨t,⟨l,r⟩,rfl⟩)⟩

def Plus (x : Surreal.{u}) (i : Ordinal.{u}) : Prop :=
  ∃ t, t < x ∧ length t = i ∧ Minimal t x t

theorem before (h : Minimal x y z) (hi : i < length z) : Plus x i ↔ Plus y i := by
  constructor
  · rintro ⟨t,ht,rfl,_,_,hm⟩
    have hxy := h.1.trans h.2.1
    refine ⟨t, ht.trans_le hxy,rfl,le_rfl,(ht.trans_le hxy).le,?_⟩
    intro v hv hw
    rcases le_total v x with h' | h'
    · exact hm v hv h'
    · exact hi.le.trans (h.2.2 v h' hw)
  · rintro ⟨t,ht,rfl,_,_,hm⟩
    have hl : t < x := lt_of_not_ge (fun e => (not_le_of_gt hi) (h.2.2 t e ht.le))
    exact ⟨t,hl,rfl,le_rfl,hl.le,fun v l r => hm v l ((r.trans h.1).trans h.2.1)⟩

theorem left (h : Minimal x y z) : ¬ Plus x (length z) := by
  rintro ⟨t,ht,he,_,_,hm⟩
  obtain ⟨v,hv,hw,hb⟩ := earlier_between (ht.trans_le h.1) he
  rcases le_total v x with e|e
  · exact (not_le_of_gt hb) (hm _ hv.le e)
  · exact (not_le_of_gt hb) (he.trans_le (h.2.2 _ e (hw.le.trans h.2.1)))

def word (x : Surreal.{u}) : Word.{u} :=
  ⟨length x,fun i => @decide (Plus x i) (Classical.propDecidable _)⟩

theorem symbol (x : Surreal.{u}) (i : Ordinal.{u}) :
    (word x).sym i = if i < length x then
      @ite ℕ (Plus x i) (Classical.propDecidable _) 2 0 else 1 := by
  classical
  simp [Word.sym,word]

theorem ordered (hxy : x < y) : Word.Below (word x) (word y) := by
  classical
  obtain ⟨z,h⟩ := separator hxy.le
  have ha := h.2.2 x le_rfl hxy.le
  have hb := h.2.2 y hxy.le le_rfl
  refine ⟨length z,?_,?_⟩
  · intro i hi
    rw [symbol,symbol,if_pos (hi.trans_le ha),if_pos (hi.trans_le hb)]
    simp only [before h hi]
  rw [symbol,symbol]
  rcases h.2.1.eq_or_lt with rfl|hz
  · have hx : length z < length x := by
      apply lt_of_le_of_ne ha
      intro e
      obtain ⟨t,l,r,ht⟩ := earlier_between hxy e.symm
      exact (not_le_of_gt ht) (e.symm.trans_le (h.2.2 t l.le r.le))
    simp [hx,left h]
  · have hy : length z < length y := by
      apply lt_of_le_of_ne hb
      intro e
      obtain ⟨t,l,r,ht⟩ := earlier_between hz e
      exact (not_le_of_gt ht) (h.2.2 t (h.1.trans l.le) r.le)
    have hp : Plus y (length z) :=
      ⟨z,hz,rfl,le_rfl,hz.le,fun t l r => h.2.2 t (h.1.trans l) r⟩
    rw [if_pos hy,if_pos hp]
    rw [if_neg (left h)]
    split <;> decide

theorem compare : Word.Below (word x) (word y) ↔ x < y := by
  refine ⟨fun h => ?_,ordered⟩
  rcases lt_trichotomy x y with e|rfl|e
  · exact e
  · exact (Word.asymmetric h h).elim
  · exact (Word.asymmetric h (ordered e)).elim

theorem trans {a b c : Word.{u}} (h : Word.Below a b) (g : Word.Below b c) :
    Word.Below a c := by
  obtain ⟨i,hi,li⟩ := h
  obtain ⟨j,hj,lj⟩ := g
  rcases lt_trichotomy i j with l|rfl|l
  · exact ⟨i,fun k hk => (hi k hk).trans (hj k (hk.trans l)),li.trans_eq (hj i l)⟩
  · exact ⟨i,fun k hk => (hi k hk).trans (hj k hk),li.trans lj⟩
  · exact ⟨j,fun k hk => (hi k (hk.trans l)).trans (hj k hk),(hi j l).trans_lt lj⟩

theorem at_index {a b : Word.{u}} (h : Word.Below a b)
    (earlier : ∀ j < i, a.sym j = b.sym j) : a.sym i ≤ b.sym i := by
  obtain ⟨k,hk,hl⟩ := h
  rcases lt_trichotomy k i with e|rfl|e
  · exact (hl.ne (earlier k e)).elim
  · exact hl.le
  · exact (hk i e).le

def Matches (w : Word.{u}) (i : Ordinal.{u}) (x : Surreal.{u}) :=
  length x = i ∧ ∀ j < i, (word x).sym j = w.sym j

theorem stop (x : Surreal.{u}) : (word x).sym (length x) = 1 := by
  simp [Word.sym,word]

theorem realise_prefix (w : Word.{u}) (i : Ordinal.{u}) (hi : i ≤ w.len) :
    ∃ x, Matches w i x := by
  induction i using Ordinal.induction with
  | h i ih =>
    let r := typein (α := i.toType) (· < ·)
    have hr (j : i.toType) : r j < i := typein_lt_self j
    choose t ht using fun j : i.toType => ih (r j) (hr j) ((hr j).le.trans hi)
    choose g hg hb using fun j => length_eq_numericBirthday (t j)
    let L := {j : i.toType // w.plus (r j) = true}
    let R := {j : i.toType // w.plus (r j) = false}
    have hstop (j : i.toType) : (word (t j)).sym (r j) = 1 := by
      rw [← (ht j).1,stop]
    have l (j : L) : Word.Below (word (t j.val)) w :=
      ⟨r j.val,(ht j.val).2,by rw [hstop]; simp [Word.sym,(hr j.val).trans_le hi,j.property]⟩
    have q (j : R) : Word.Below w (word (t j.val)) :=
      ⟨r j.val,fun k hk => ((ht j.val).2 k hk).symm,by
        rw [hstop]; simp [Word.sym,(hr j.val).trans_le hi,j.property]⟩
    let p : PGame.{u} := ⟨L,R,fun j => (g j.val).val,fun j => (g j.val).val⟩
    have np : p.Numeric := by
      refine PGame.Numeric.mk (x := p) (fun (j : L) (k : R) => ?_) (fun (j : L) => (g j.val).property)
        (fun (j : R) => (g j.val).property)
      have aux := compare.mp (trans (l j) (q k))
      rw [← hg j.val,← hg k.val] at aux
      exact aux
    let v := Surreal.mk p np
    have hv : length v ≤ i := by
      refine (csInf_le' (s := numericBirthdays v) ⟨⟨p,np⟩,rfl,rfl⟩).trans ?_
      apply le_of_not_gt
      intro e
      rcases PGame.lt_birthday_iff.mp e with ⟨j,hj⟩|⟨j,hj⟩
      · exact (not_le_of_gt (hr j.val)) (hj.trans_eq ((hb j.val).trans (ht j.val).1))
      · exact (not_le_of_gt (hr j.val)) (hj.trans_eq ((hb j.val).trans (ht j.val).1))
    have matchAll : ∀ k < i, (word v).sym k = w.sym k := by
      intro k
      induction k using Ordinal.induction with
      | h k hk =>
        intro hki
        obtain ⟨j,rfl⟩ := typein_surj (α := i.toType) (· < ·)
          (show k < type (α := i.toType) (· < ·) by rw [type_toType]; exact hki)
        have same (m) (hm : m < r j) : (word v).sym m = (word (t j)).sym m :=
          (hk _ hm (hm.trans (hr j))).trans ((ht j).2 m hm).symm
        change (word v).sym (r j) = w.sym (r j)
        cases e : w.plus (r j) with
        | false =>
          have a : v < t j := by
            rw [← hg j]
            exact Surreal.mk_lt_mk_moveRight np (show R from ⟨j,e⟩)
          have b := at_index (ordered a) same
          rw [hstop] at b
          have c := (ordered a)
          obtain ⟨m,hm,lt⟩ := c
          have d : m ≤ r j := by
            by_contra! f
            have eq := hm _ f
            rw [hstop] at eq
            have len : length v ≤ r j := by
              by_contra! h
              simp [Word.sym,word,h] at eq
              split at eq <;> contradiction
            simp [Word.sym,word,not_lt.mpr (len.trans f.le),
              not_lt.mpr ((ht j).1.le.trans f.le)] at lt
          have a' : m = r j := d.antisymm (le_of_not_gt (fun f => lt.ne (same _ f)))
          rw [a',hstop] at lt
          rw [show w.sym (r j) = 0 by simp [Word.sym,e,(hr j).trans_le hi]]
          omega
        | true =>
          have a : t j < v := by
            rw [← hg j]
            exact Surreal.mk_moveLeft_lt_mk np (show L from ⟨j,e⟩)
          obtain ⟨m,hm,lt⟩ := ordered a
          have d : m ≤ r j := by
            by_contra! f
            have eq := (hm _ f).symm
            rw [hstop] at eq
            have len : length v ≤ r j := by
              by_contra! h
              simp [Word.sym,word,h] at eq
              split at eq <;> contradiction
            simp [Word.sym,word,not_lt.mpr (len.trans f.le),
              not_lt.mpr ((ht j).1.le.trans f.le)] at lt
          have a' : m = r j := d.antisymm (le_of_not_gt (fun f => lt.ne (same _ f).symm))
          rw [a',hstop] at lt
          rw [show w.sym (r j) = 2 by simp [Word.sym,e,(hr j).trans_le hi]]
          unfold Word.sym at lt ⊢
          split_ifs at lt ⊢ <;> omega
    refine ⟨v,hv.antisymm (le_of_not_gt ?_),matchAll⟩
    intro e
    have he := matchAll _ e
    rw [stop] at he
    simp [Word.sym,e.trans_le hi] at he
    split at he <;> contradiction

theorem unique_prefix (w : Word.{u}) (i : Ordinal.{u}) (hi : i ≤ w.len) :
    ∃! x, Matches w i x := by
  obtain ⟨x,hx⟩ := realise_prefix w i hi
  refine ⟨x,hx,?_⟩
  intro y hy
  have eq (j) : (word x).sym j = (word y).sym j := by
    rcases lt_or_ge j i with h|h
    · exact (hx.2 _ h).trans (hy.2 _ h).symm
    · simp [Word.sym,word,hx.1,hy.1,not_lt.mpr h]
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨j,_,hj⟩ := ordered h
    exact (hj.ne (eq j)).elim
  · exact h.symm
  · obtain ⟨j,_,hj⟩ := ordered h
    exact (hj.ne (eq j).symm).elim

end Address

/-- One representative position for each pair. Count the first minus
of each minus run. If a final plus run has no minus block, count its
first plus too. No successor assumption on a run's first index. -/
def Word.marker (w : Word.{u}) (i : Ordinal.{u}) : Prop :=
  (∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ w.plus k ≠ w.plus i) ∧
  (w.plus i = false ∨ ∀ k, i ≤ k → k < w.len → w.plus k = true)

abbrev Word.positions (w : Word.{u}) :=
  {j : w.len.toType // w.marker (typein (α := w.len.toType) (· < ·) j)}

instance (w : Word.{u}) : IsWellOrder w.positions (· < ·) where
  wf := InvImage.wf (fun i : w.positions => i.val)
    (IsWellFounded.wf (r := (· < ·)) (α := w.len.toType))

def Word.count (w : Word.{u}) : Ordinal.{u} :=
  type (α := w.positions) (· < ·)

def phi (x : Surreal.{u}) := (Address.word x).count

theorem count_le (w : Word.{u}) : w.count ≤ w.len := by
  let f : w.positions → w.len.toType := fun i => i.val
  have h : StrictMono f := fun _ _ e => e
  exact (RelEmbedding.ofMonotone f h).ordinal_type_le.trans_eq (type_toType _)

theorem phi_le (x : Surreal.{u}) : phi x ≤ length x := count_le _

theorem phi_zero : phi (0 : Surreal.{u}) = 0 :=
  le_antisymm ((phi_le _).trans_eq length_zero) (Ordinal.zero_le _)

namespace Word
variable {a b : Word.{u}}

def Prefix (a b : Word.{u}) := a.len ≤ b.len ∧ ∀ i < a.len, a.plus i = b.plus i

/-- The final unpaired plus may acquire a following minus. Move its
marker to the first such minus. All earlier markers are fixed. -/
theorem move_marker (h : Prefix a b) {i : Ordinal.{u}} (hi : i < a.len) (m : a.marker i) :
    ∃ j, j < b.len ∧ b.marker j ∧ i ≤ j ∧ (a.plus i = false → j = i) := by
  have hb := hi.trans_le h.1
  have prior : ∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ b.plus k ≠ b.plus i := by
    intro j hj
    obtain ⟨k,l,r,d⟩ := m.1 j hj
    rw [h.2 i hi,h.2 k (r.trans hi)] at d
    exact ⟨k,l,r,d⟩
  by_cases e : a.plus i = false
  · exact ⟨i,hb,⟨prior,Or.inl ((h.2 i hi).symm.trans e)⟩,le_rfl,fun _ => rfl⟩
  let s := {k | i ≤ k ∧ k < b.len ∧ b.plus k = false}
  by_cases f : s.Nonempty
  · obtain ⟨l,r,d⟩ := (show i ≤ sInf s ∧ sInf s < b.len ∧ b.plus (sInf s) = false
        from csInf_mem f)
    refine ⟨sInf s,r,⟨?_,Or.inl d⟩,l,fun g => (e g).elim⟩
    intro j hj
    rcases le_total j i with q|q
    · have ne : b.plus i ≠ b.plus (sInf s) := fun he => e ((h.2 i hi).trans (he.trans d))
      exact ⟨i,q,lt_of_le_of_ne l (fun he => ne (congrArg b.plus he)),ne⟩
    exact ⟨j,le_rfl,hj,fun he => (not_le_of_gt hj)
      (csInf_le' (s := s) ⟨q,hj.trans r,he.trans d⟩)⟩
  · refine ⟨i,hb,⟨prior,Or.inr ?_⟩,le_rfl,fun _ => rfl⟩
    intro k l r
    cases d : b.plus k with
    | false => exact (f ⟨k,l,r,d⟩).elim
    | true => rfl

def index (w : Word.{u}) (p : w.positions) := typein (α := w.len.toType) (· < ·) p.val

theorem count_mono (h : Prefix a b) : a.count ≤ b.count := by
  have transport (p : a.positions) : ∃ q : b.positions, a.index p ≤ b.index q ∧
      (a.plus (a.index p) = false → b.index q = a.index p) := by
    obtain ⟨j,hj,hb,hl,he⟩ := move_marker h (typein_lt_self p.val) p.property
    obtain ⟨t,ht⟩ := typein_surj (α := b.len.toType) (· < ·)
      (show j < type (α := b.len.toType) (· < ·) by rw [type_toType]; exact hj)
    subst j
    exact ⟨⟨t,hb⟩,hl,he⟩
  choose f hf he using transport
  have mono : StrictMono f := by
    intro p q hpq
    have lt : a.index p < a.index q := (typein_lt_typein _).mpr hpq
    have minus : a.plus (a.index p) = false := by
      rcases p.property.2 with e|e
      · exact e
      obtain ⟨k,l,r,d⟩ := q.property.1 _ lt
      have hq : a.index q < a.len := typein_lt_self q.val
      exact (d ((e k l (r.trans hq)).trans (e _ lt.le hq).symm)).elim
    exact (typein_lt_typein (α := b.len.toType) (· < ·)).mp
      ((he p minus).trans_lt (lt.trans_le (hf q)))
  exact (RelEmbedding.ofMonotone f mono).ordinal_type_le

end Word

theorem phi_prefix {x y : Surreal.{u}} (h : Word.Prefix (Address.word x) (Address.word y)) :
    phi x ≤ phi y := Word.count_mono h

open scoped NaturalOps
/-- The original conditional route via the presentation interface.
See B045.lean for the unconditional theorem on this same address. -/
theorem onAddresses {R : Type*} [AddZeroClass R]
    (G : Presentation phi Word.{u} Word.{u} R) :
    (∀ x y, infPart (phi.{u} (x+y)) ≤ infPart (phi.{u} x) ♯ infPart (phi.{u} y)) ∧
    (∀ x y, phi.{u} (x+y) < (phi.{u} x ♯ phi.{u} y) + omega0) ∧
    IsLeast {xi | Uniform phi.{u} xi} omega0 ∧
    (∀ xi, ∃ x y, phi.{u} y < phi.{u} x ∧ crosses (phi.{u} x) (phi.{u} y) ∧
      phi.{u} x + phi.{u} y + xi < phi.{u} (x+y)) ∧
    (∀ x y, separated (phi.{u} x) (phi.{u} y) → phi.{u} (x+y) < phi.{u} x + phi.{u} y + omega0) :=
  onSurreal G
end Dissertation.B045
