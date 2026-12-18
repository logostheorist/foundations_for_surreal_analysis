import SurrealAnalysis.Pairs.Terminal

noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal
open Dissertation.B060 (length)

abbrev Mark := Key Scale.{u} Scale.{u}
def level : Mark.{u} → Scale.{u}
  | .start d => d
  | .term d _ => d

def tag : Mark.{u} → Ordinal.{u}
  | .start _ => omega0
  | .term _ n => n

def prior (a b : Mark.{u}) :=
  (level b).val < (level a).val ∨ level a = level b ∧ tag a < tag b

def occurs (x : Surreal.{u}) (e : Scale.{u}) : Mark.{u} → Ordinal.{u} → Prop
  | .start d, i => Fresh x e d ∧ stamp x e d = i
  | .term d n, i => e = d ∧ terminal x d n i

def placed (x : Surreal.{u}) (a : Mark.{u}) (i : Ordinal.{u}) := ∃ e, occurs x e a i
def marked (x : Surreal.{u}) (i : Ordinal.{u}) := ∃ a, placed x a i

variable {x : Surreal.{u}} {e d f : Scale.{u}} {a b c : Mark.{u}} {i j : Ordinal.{u}}

theorem prior.trans (u : prior a b) (v : prior b c) : prior a c := by
  rcases u with u|⟨r,s⟩ <;> rcases v with v|⟨m,n⟩
  · exact .inl (v.trans u)
  · exact .inl (m ▸ u)
  · exact .inl (r.symm ▸ v)
  · exact .inr ⟨r.trans m,s.trans n⟩

theorem prior.irrefl (a : Mark.{u}) : ¬prior a a := by
  rintro (r|⟨_,r⟩) <;> exact lt_irrefl _ r

theorem occurs.bounds (h : occurs x e a i) :
    e ∈ active x ∧ length (head x e) ≤ i ∧ i ≤ length (e.strict.trunc x) ∧
    e.val ≤ (level a).val := by
  cases a with
  | start d =>
    obtain ⟨p,rfl⟩ := h
    exact ⟨p.1,p.bounds.1,p.bounds.2.le.trans (unit_at p.1).1.2.1,(down_inside p.2.1).le⟩
  | term d n =>
    obtain ⟨rfl,g,t,_⟩ := h
    obtain ⟨l,r⟩ := endMark.bounds g t
    exact ⟨g,(starts g).1.le.trans l,r,le_rfl⟩

theorem occurs.cross (h : occurs x e a i) (g : occurs x f b j) (l : f.val < e.val) :
    i < j ∧ prior a b := by
  obtain ⟨u,_,q,k⟩ := h.bounds
  obtain ⟨v,r,_,_⟩ := g.bounds
  have lt : i ≤ length (head x f) := q.trans (ordered l x)
  cases b with
  | term d n =>
    obtain ⟨rfl,_,w,_⟩ := g
    exact ⟨lt.trans_lt ((starts v).1.trans_le (endMark.bounds v w).1),.inl (l.trans_le k)⟩
  | start d =>
    obtain ⟨s,rfl⟩ := g
    have t := s.le (f := e) ⟨u,l⟩
    have o : prior a (.start d) := by
      rcases (t.trans k).eq_or_lt with z|z
      · refine .inr ⟨ext_val z.symm,?_⟩
        cases a with
        | start m => exact (not_le_of_gt (show e.val < (level (.start m)).val from
            down_inside h.1.2.1) (z.ge.trans t)).elim
        | term m n => exact nat_lt_omega0 n
      · exact .inl z
    refine ⟨?_,o⟩
    by_cases a' : keepSign x f d.exponent.len
    · exact lt.trans_lt (visit.info v (s.date a')).1
    have p := s.deleted a'
    rcases t.eq_or_lt with eq|lt'
    rotate_left
    ·
      have k' := (q.trans (ordered lt' x)).trans_lt (grows p.1.1.1)
      rw [previous_head p.1] at r
      exact k'.trans_le r
    have eq := ext_val eq
    subst d
    refine lt_of_lt_of_le (b := length (e.strict.trunc x)) ?_ ((ordered l x).trans r)
    cases a with
    | start m =>
      obtain ⟨z,rfl⟩ := h
      exact z.bounds.2.trans_le (unit_at u).1.2.1
    | term m n =>
      obtain ⟨rfl,_,w,_⟩ := h
      exact endMark.strict u p.2 w

theorem occurs.local_order (h : occurs x e a i) (g : occurs x e b j) :
    (i < j ↔ prior a b) ∧ (i = j ↔ a = b) := by
  cases a with
  | start d =>
    obtain ⟨p,rfl⟩ := h
    cases b with
    | start f =>
      obtain ⟨q,rfl⟩ := g
      rcases lt_trichotomy d.exponent.len f.exponent.len with l|l|l
      · have u := p.order q l
        have v := nested_down p.2.1 q.2.1 l
        exact ⟨iff_of_true u (.inl v),iff_of_false u.ne (fun z =>
          v.ne (congrArg (fun k => (level k).val) z.symm))⟩
      · have m := p.2.1.1
        rw [l] at m
        have eq := branch_unique m q.2.1.1
        subst d
        simp [prior.irrefl]
      · have u := q.order p l
        have v : prior (.start f) (.start d) := .inl (nested_down q.2.1 p.2.1 l)
        exact ⟨iff_of_false (not_lt.mpr u.le) (fun z => prior.irrefl _ (v.trans z)),
          iff_of_false u.ne.symm (fun z => prior.irrefl _ (z ▸ v))⟩
    | term f n =>
      obtain ⟨rfl,u,t,_⟩ := g
      have l := p.bounds.2.trans_le (endMark.bounds u t).1
      exact ⟨iff_of_true l (.inl (down_inside p.2.1)),iff_of_false l.ne (by simp)⟩
  | term d n =>
    obtain ⟨rfl,u,t,w⟩ := h
    cases b with
    | start f =>
      obtain ⟨q,rfl⟩ := g
      have l := q.bounds.2.trans_le (endMark.bounds u t).1
      have v : prior (.start f) (.term e n) := .inl (down_inside q.2.1)
      exact ⟨iff_of_false (not_lt.mpr l.le) (fun z => prior.irrefl _ (v.trans z)),
        iff_of_false l.ne.symm (by simp)⟩
    | term f m =>
      obtain ⟨rfl,_,s,z⟩ := g
      have a : i < j ↔ n < m := by
        constructor
        · intro l
          have r := Word.rank_strict (w := word x) t l
          rw [w,z] at r; exact_mod_cast r
        · intro l
          exact lt_of_not_ge fun b => by
            have v := (word x).rank_mono (endMark x e) b
            rw [w,z] at v; exact (not_le_of_gt l) (by exact_mod_cast v)
      have b : i = j ↔ n = m := by
        constructor
        · rintro rfl; exact_mod_cast (w.symm.trans z)
        · rintro rfl
          rcases lt_trichotomy i j with l|l|l
          · exact (lt_irrefl _ (a.mp l)).elim
          · exact l
          · exact ((Word.rank_strict (w := word x) s l).ne (z.trans w.symm)).elim
      simpa [prior,level,tag] using And.intro a b

theorem placed.order (h : placed x a i) (g : placed x b j) : (i < j ↔ prior a b) ∧ (i = j ↔ a = b) := by
  obtain ⟨e,u⟩ := h
  obtain ⟨f,v⟩ := g
  rcases lt_trichotomy f.val e.val with l|l|l
  · obtain ⟨p,q⟩ := u.cross v l
    exact ⟨iff_of_true p q,iff_of_false p.ne (fun z => prior.irrefl _ (z ▸ q))⟩
  · have t := ext_val l
    subst f
    exact u.local_order v
  · obtain ⟨p,q⟩ := v.cross u l
    exact ⟨iff_of_false (not_lt.mpr p.le) (fun z => prior.irrefl _ (q.trans z)),
      iff_of_false p.ne.symm (fun z => prior.irrefl _ (z ▸ q))⟩

theorem placed_iff : (∃ i, placed x a i) ↔ a ∈ keys pref (supp dyadic (coeff x)) := by
  cases a with
  | start d =>
    change (∃ i e, Fresh x e d ∧ stamp x e d = i) ↔ ∃ e, coeff x e ≠ 0 ∧ d ∈ pref e
    simp only [nonzero_iff,fresh_iff.symm]
    exact ⟨fun ⟨_,e,g,_⟩ => fresh_iff.mpr ⟨e,g⟩,fun h =>
      let ⟨e,g⟩ := fresh_iff.mp h
      ⟨_,e,g,rfl⟩⟩
  | term d n =>
    change (∃ i e, e = d ∧ terminal x d n i) ↔ coeff x d ≠ 0 ∧ (n = 0 ∨ ¬ dyadic (coeff x d))
    rw [nonzero_iff,← terminal_iff]
    simp

end Dissertation.B045.Scale
