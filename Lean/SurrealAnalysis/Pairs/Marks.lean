import SurrealAnalysis.Pairs.CompareCounts

/-! The prefix mark at a minus sign is indexed by the scale just
before that sign. Its position among terminal keys depends only on
the scale, even when cancellation changes its first occurrence. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {e d f g : Scale.{u}} {x y : Surreal.{u}} {i j k l : Ordinal.{u}}

def Down (e : Scale.{u}) (i : Ordinal.{u}) :=
  e.exponent.sym i = 0 ∧ ∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ e.exponent.sym k = 2

def pref (e : Scale.{u}) : Set Scale.{u} :=
  {d | d.exponent.branch e.exponent d.exponent.len ∧ Down e d.exponent.len}

def Fresh (x : Surreal.{u}) (e d : Scale.{u}) :=
  e ∈ active x ∧ d ∈ pref e ∧ ¬shared x e d.exponent.len

theorem Down.lt (p : Down e i) : i < e.exponent.len := by
  by_contra u
  have f := p.1
  rw [Word.sym,if_neg u] at f
  contradiction

theorem down_inside (p : d ∈ pref e) : e.val < d.val :=
  exponent_compare.mp (Word.minus_lt p.1 p.2.1)

theorem also_pref (p : d ∈ pref e) (t : e.exponent.Through f.exponent d.exponent.len) :
    d ∈ pref f := by
  refine ⟨⟨rfl,fun j u => (p.1.2 _ u).trans (t _ u.le)⟩,
    (t _ le_rfl).symm.trans p.2.1,?_⟩
  intro j u
  obtain ⟨k,a,b,s⟩ := p.2.2 _ u
  exact ⟨k,a,b,(t _ b.le).symm.trans s⟩

theorem Fresh.le (p : Fresh x e d) (h : earlier x e f) : d.val ≤ f.val :=
  le_of_not_gt fun r => p.2.2 ((rule_I p.2.1.1 p.2.1.2.1).mpr ⟨f,h,r⟩)

theorem fresh_iff :
    (∃ e ∈ active x, d ∈ pref e) ↔ ∃ e, Fresh x e d := by
  constructor
  · rintro ⟨e,h,p⟩
    let s := {f : active x | d ∈ pref f.val}
    have hs : s.Nonempty := ⟨⟨e,h⟩,p⟩
    let f := (wf_support x).min s hs
    have hf : d ∈ pref f.val := (wf_support x).min_mem s hs
    refine ⟨f.val,f.property,hf,?_⟩
    rintro ⟨g,⟨hg,lt⟩,t⟩
    exact (wf_support x).not_lt_min s hs (show (⟨g,hg⟩ : active x) ∈ s from also_pref hf t) lt
  · rintro ⟨e,h,p,_⟩
    exact ⟨e,h,p⟩

theorem Fresh.unique (a : Fresh x e d) (b : Fresh x f d) : e = f := by
  rcases lt_trichotomy e.val f.val with l|q|l
  · exact ((not_lt_of_ge (a.le ⟨b.1,l⟩)) (down_inside b.2.1)).elim
  · exact ext_val q
  · exact ((not_lt_of_ge (b.le ⟨a.1,l⟩)) (down_inside a.2.1)).elim

theorem nested_down (a : d ∈ pref e) (b : f ∈ pref e)
    (h : d.exponent.len < f.exponent.len) : f.val < d.val := by
  have g : e.exponent.Through f.exponent d.exponent.len :=
    fun j l => (b.1.2 j (l.trans_lt h)).symm
  exact down_inside (also_pref a g)

theorem Fresh.deleted (a : Fresh x e d) (b : ¬ keepSign x e d.exponent.len) :
    previous x e d ∧ ¬dyadic (coeff x d) := by
  apply (rule_II a.2.1.1).mp
  exact by_contra fun v => b (fun _ => ⟨a.2.2,v⟩)

def visit (x : Surreal.{u}) (e : Scale.{u}) (i k : Ordinal.{u}) :=
  i < e.exponent.len ∧ ∃ d y, d.exponent.branch e.exponent i ∧ At x e d y ∧ length y = k

theorem visit.exists (h : e ∈ active x) (hi : i < e.exponent.len) (a : keepSign x e i) :
    ∃ k, visit x e i k := by
  obtain ⟨d,b,_⟩ := has_branch e hi
  obtain ⟨y,v⟩ := (survives_iff h b hi).mp a
  exact ⟨_,hi,d,y,b,v,rfl⟩

theorem visit.keep (h : e ∈ active x) (a : visit x e i k) : keepSign x e i := by
  obtain ⟨u,d,y,b,g,_⟩ := a
  exact (survives_iff h b u).mpr ⟨y,g⟩

theorem visit.info (h : e ∈ active x) (a : visit x e i k) :
    length (head x e) < k ∧ k < length (unitPoint x e) ∧ (word x).sym k = signAt x e i := by
  obtain ⟨u,d,y,b,g,rfl⟩ := a
  obtain ⟨l,_,s⟩ := sign_of_scale h b u g
  refine ⟨l,?_,s⟩
  by_contra! v
  have r := (original b u).2
  exact lt_asymm (At.ancestor h (unit_at h) g v
    (fun eq => r.ne (congrArg (fun f : Scale => length f.val) eq.symm))).2 r

theorem visit.order (h : e ∈ active x) (a : visit x e i k) (b : visit x e j l)
    (lt : i < j) : k < l := by
  obtain ⟨_,d,y,p,r,rfl⟩ := a
  obtain ⟨_,f,z,q,t,rfl⟩ := b
  exact ordered_stretches h p q r t lt

theorem visit.full (h : e ∈ active x)
    (u : length (head x e) < k) (v : k < length (unitPoint x e)) :
    ∃ i, visit x e i k := by
  obtain ⟨j,⟨l,d,y,g,w,b⟩,_⟩ := block_cover h u v
  exact ⟨_,(Word.rank_iff _ _ _ _).mp l,d,y,b,g,w⟩

end Dissertation.B045.Scale
