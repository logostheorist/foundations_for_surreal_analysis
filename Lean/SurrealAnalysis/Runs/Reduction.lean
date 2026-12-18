import SurrealAnalysis.NormalForms.Translation

/-! Gonshor, pp. 84-85. Original exponent words, including the word of the
immediate predecessor, are used for both tests. The second deletion is
only available at a successor in the decreasing support. -/
noncomputable section
universe u
namespace Dissertation.B045
open Ordinal Address
open Dissertation.B060 (length)

namespace Scale
variable {e d f : Scale.{u}} {x t : Surreal.{u}} {i : Ordinal.{u}}

def earlier (x : Surreal.{u}) (e f : Scale.{u}) :=
  f ∈ active x ∧ e.val < f.val

def previous (x : Surreal.{u}) (e d : Scale.{u}) :=
  earlier x e d ∧ ∀ f, earlier x e f → d.val ≤ f.val

def shared (x : Surreal.{u}) (e : Scale.{u}) (i : Ordinal.{u}) :=
  ∃ f, earlier x e f ∧ e.exponent.Through f.exponent i

def exceptional (x : Surreal.{u}) (e : Scale.{u}) (i : Ordinal.{u}) :=
  ∃ d, previous x e d ∧ ¬ dyadic (coeff x d) ∧ d.exponent.branch e.exponent i

def keepSign (x : Surreal.{u}) (e : Scale.{u}) (i : Ordinal.{u}) :=
  e.exponent.sym i = 0 → ¬ shared x e i ∧ ¬ exceptional x e i

def reduced (x : Surreal.{u}) (e : Scale.{u}) :=
  e.exponent.keep (keepSign x e)

theorem rule_I (hd : d.exponent.branch e.exponent i) (sg : e.exponent.sym i = 0) :
    shared x e i ↔ ∃ f, earlier x e f ∧ f.val < d.val := by
  constructor
  · rintro ⟨f,g,u⟩
    exact ⟨f,g,(shared_iff hd sg g.2).mp u⟩
  · rintro ⟨f,g,u⟩
    exact ⟨f,g,(shared_iff hd sg g.2).mpr u⟩

theorem rule_II (hd : d.exponent.branch e.exponent i) :
    exceptional x e i ↔ previous x e d ∧ ¬ dyadic (coeff x d) := by
  constructor
  · rintro ⟨f,h,k,g⟩
    rw [branch_unique hd g]
    exact ⟨h,k⟩
  · exact fun h => ⟨d,h.1,h.2,hd⟩

theorem keep_minus (hd : d.exponent.branch e.exponent i) (sg : e.exponent.sym i = 0) :
    keepSign x e i ↔
      (∀ f, earlier x e f → d.val < f.val) ∨ (previous x e d ∧ dyadic (coeff x d)) := by
  have l := exponent_compare.mp (Word.minus_lt hd sg)
  rw [keepSign, (show (e.exponent.sym i = 0 → ¬shared x e i ∧ ¬exceptional x e i) ↔
    ¬shared x e i ∧ ¬exceptional x e i from ⟨fun h => h sg,fun h _ => h⟩),
    rule_I hd sg, rule_II hd]
  constructor
  · rintro ⟨a,b⟩
    have g : ∀ f, earlier x e f → d.val ≤ f.val :=
      fun f h => le_of_not_gt (fun t => a ⟨f,h,t⟩)
    by_cases k : d ∈ active x
    · have p : previous x e d := ⟨⟨k,l⟩,g⟩
      exact .inr ⟨p,by_contra (fun u => b ⟨p,u⟩)⟩
    · exact .inl fun f h => lt_of_le_of_ne (g f h) (fun u =>
        k (by rw [ext_val u]; exact h.1))
  · rintro (a|⟨p,b⟩)
    · exact ⟨fun ⟨f,h,g⟩ => g.asymm (a f h),fun ⟨p,_⟩ => (lt_irrefl _) (a _ p.1)⟩
    · exact ⟨fun ⟨f,h,g⟩ => (not_le_of_gt g) (p.2 _ h),fun ⟨_,u⟩ => u b⟩

theorem exception_unique (h : exceptional x e i) {j} (g : exceptional x e j) : i = j := by
  obtain ⟨d,p,_,a⟩ := h
  obtain ⟨f,q,_,b⟩ := g
  have eq := ext_val ((p.2 _ q.1).antisymm (q.2 _ p.1))
  subst f
  exact a.1.symm.trans b.1

theorem deleted_initial
    (del : ¬ keepSign x e i) (j) (hj : j < i) (m : e.exponent.sym j = 0) :
    ¬ keepSign x e j := by
  intro k
  apply del
  intro _
  constructor
  · rintro ⟨f,g,t⟩
    exact (k m).1 ⟨f,g,t.shorten hj.le⟩
  · rintro ⟨d,p,_,h⟩
    exact (k m).1 ⟨d,p.1,fun r hr => (h.2 r (hr.trans_lt hj)).symm⟩

theorem keep_actual (h : keepSign x e i) (l : i < e.exponent.len) :
    let j := e.exponent.rank (keepSign x e) i
    j < (reduced x e).len ∧ (reduced x e).sym j = e.exponent.sym i := by
  have t := e.exponent.at_rank (keepSign x e) (i := i) (fun _ => h)
  exact ⟨(Word.rank_iff _ _ _ _).mpr (t.trans_lt l), by
    rw [reduced,Word.sym_keep,t]⟩

/-- An exponent prefix comes from a genuine sign prefix of monomials. -/
theorem original (hd : d.exponent.branch e.exponent i) (hi : i < e.exponent.len) :
    (word d.val).Prefix (word e.val) ∧ length d.val < length e.val := by
  obtain ⟨f,g⟩ := (show ∃ f : Scale.{u}, Matches (word e.val)
      ((word e.val).atPos e.atScale i) f.val from
      (word e.val).member e.atScale _ ((Word.rank_iff _ _ _ _).mp hi))
  have lt : length f.val < length e.val :=
    g.1.trans_lt ((Word.rank_iff _ _ _ _).mp hi)
  have m : Matches (word e.val) (length f.val) f.val := by rw [g.1]; exact g
  have b := exponent_branch m lt.le
  have eq := (word e.val).at_rank e.atScale
    (show length f.val < (word e.val).len → e.atScale (length f.val) from fun _ => ⟨f,m⟩)
  rw [((word e.val).increasing e.atScale).injective (eq.trans g.1)] at b
  rw [branch_unique hd b]
  refine ⟨⟨lt.le,?_⟩,lt⟩
  intro j hj
  have a := m.2 _ hj
  simp only [Word.sym, if_pos hj, if_pos (show j < (word e.val).len from hj.trans lt)] at a
  cases q : (word f.val).plus j <;> cases r : (word e.val).plus j <;> simp_all

theorem simplest (e : Scale.{u}) (p : 0 < t) (a : Dom t e.val) (b : Dom e.val t) :
    (word e.val).Prefix (word t) := by
  apply min_prefix
  rcases le_total e.val t with l|l
  · refine .inl ⟨le_rfl,l,?_⟩
    intro y u v
    have q := e.pos.trans_le u
    exact e.first y q ((Dom.of_le (by rw [abs_of_pos q,abs_of_pos p]; exact v)).trans a)
      (Dom.of_le (by rw [abs_of_pos q,abs_of_pos e.pos]; exact u))
  · refine .inr ⟨l,le_rfl,?_⟩
    intro y u v
    have q := p.trans_le u
    exact e.first y q (Dom.of_le (by rw [abs_of_pos q,abs_of_pos e.pos]; exact v))
      (b.trans (Dom.of_le (by rw [abs_of_pos q,abs_of_pos p]; exact u)))

/-- Exactly the open part of the support gap, excluding the immediate
predecessor. The translated prefix is then governed by weak simplicity. -/
theorem gap_iff :
    (∀ f, earlier x e f → d.val < f.val) ↔ d.weak.Simple (e.weak.trunc x) := by
  rw [← show d.weak.trunc (e.weak.trunc x) = e.weak.trunc x ↔ d.weak.Simple (e.weak.trunc x) from
    ⟨fun a => a ▸ d.weak.simple (e.weak.trunc x),d.weak.same⟩]
  constructor
  · intro h
    apply coeff_injective
    funext f
    rw [weak_coeff,weak_coeff]
    split
    · rfl
    next g =>
      split
      next j => exact (not_ne_iff.mp (fun a => g (h f ⟨(f.nonzero_iff).mp a,j⟩))).symm
      · rfl
  · intro h f hf
    by_contra g
    have t := congrArg (fun y => coeff y f) h
    simp only [weak_coeff,if_neg g,if_pos hf.2] at t
    exact (f.nonzero_iff.mpr hf.1) t.symm

end Scale
end Dissertation.B045
