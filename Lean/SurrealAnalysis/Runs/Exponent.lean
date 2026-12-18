import SurrealAnalysis.NormalForms.NormalForm
import Mathlib.SetTheory.Ordinal.Enum

/-! Compress an ordinal sign word by keeping selected positions.
The tail from len onward is included only to totalize enumOrd. -/
noncomputable section
universe u
namespace Dissertation.B045
open Ordinal Address
open Dissertation.B060 (length)
namespace Word
variable (w : Word.{u}) (P : Ordinal.{u} → Prop)

def tape := {i | i < w.len → P i}
theorem unbounded : ¬ BddAbove (w.tape P) := by
  rintro ⟨a,ha⟩
  have g := ha (a := Order.succ (max w.len a)) (fun h =>
    ((not_le_of_gt h) ((le_max_left _ _).trans (Order.le_succ _))).elim)
  exact (not_le_of_gt ((le_max_right _ _).trans_lt (Order.lt_succ _))) g

def atPos := enumOrd (w.tape P)
theorem increasing : StrictMono (w.atPos P) := enumOrd_strictMono (w.unbounded P)
theorem member (i) : w.atPos P i < w.len → P (w.atPos P i) :=
  enumOrd_mem (w.unbounded P) i

def rank (i : Ordinal.{u}) := sInf {j | i ≤ w.atPos P j}
theorem rank_ge (i : Ordinal.{u}) : i ≤ w.atPos P (w.rank P i) :=
  csInf_mem (s := {j | i ≤ w.atPos P j}) ⟨i,le_enumOrd_self (w.unbounded P)⟩
theorem rank_iff (i j : Ordinal.{u}) : j < w.rank P i ↔ w.atPos P j < i := by
  constructor
  · intro h
    exact lt_of_not_ge fun e => (not_le_of_gt h) (csInf_le' e)
  · intro h
    exact lt_of_not_ge fun e => (not_le_of_gt h)
      ((w.rank_ge P i).trans ((w.increasing P).monotone e))

theorem at_rank {i} (g : i < w.len → P i) : w.atPos P (w.rank P i) = i := by
  obtain ⟨j,hj⟩ := enumOrd_surjective (w.unbounded P) (show i ∈ w.tape P from g)
  exact ((w.increasing P).monotone (show w.rank P i ≤ j from
    csInf_le' (show i ≤ w.atPos P j from hj.ge))).trans_eq hj |>.antisymm (w.rank_ge P i)

def keep : Word.{u} := ⟨w.rank P w.len,fun i => w.plus (w.atPos P i)⟩

theorem sym_keep (i) : (w.keep P).sym i = w.sym (w.atPos P i) := by
  simp only [sym,keep,rank_iff]

/-- Agreement before a common retained position gives the same enumerator
up to and including that position. -/
theorem common {v : Word.{u}} {Q : Ordinal.{u} → Prop} {d : Ordinal.{u}}
    (h : ∀ i ≤ d, i ∈ w.tape P ↔ i ∈ v.tape Q)
    (j) (hj : w.atPos P j ≤ d) : w.atPos P j = v.atPos Q j := by
  induction j using Ordinal.induction with
  | h j ih =>
    have le : v.atPos Q j ≤ w.atPos P j := by
      apply enumOrd_le_of_forall_lt ((h _ hj).mp (w.member P j))
      intro i hi
      have t := w.increasing P hi
      exact (ih _ hi (t.le.trans hj)).symm.trans_lt t
    refine le_antisymm ?_ le
    apply enumOrd_le_of_forall_lt ((h _ (le.trans hj)).mpr (v.member Q j))
    intro i hi
    exact (ih _ hi ((w.increasing P hi).le.trans hj)).trans_lt (v.increasing Q hi)
end Word

namespace Scale
variable {e f : Scale.{u}}

/-- Each earlier monomial prefix contributes the sign deciding the branch
at that scale. The scale's own day is the end marker. -/
def atScale (e : Scale.{u}) (i : Ordinal.{u}) : Prop :=
  ∃ d : Scale.{u}, Matches (word e.val) i d.val

def exponent (e : Scale.{u}) := (word e.val).keep e.atScale

theorem interval_scale (h : e.val ≤ f.val) :
    ∃ d : Scale.{u}, Minimal e.val f.val d.val := by
  obtain ⟨z,l,r,g⟩ := separator h
  have p := e.pos.trans_le l
  obtain ⟨m,a,b⟩ := exists_scale p.ne'
  have c := m.first z p a b
  rcases lt_or_ge m.val e.val with u|u
  · have t : Dom e.val m.val :=
      (Dom.of_le (by rw [abs_of_pos e.pos,abs_of_pos p]; exact l)).trans a
    exact (smaller u t).elim
  rcases lt_or_ge f.val m.val with v|v
  · have t : Dom m.val f.val := b.trans (Dom.of_le (by
      rw [abs_of_pos p,abs_of_pos f.pos]; exact r))
    exact (smaller v t).elim
  exact ⟨m,u,v,fun t j k => c.trans (g t j k)⟩

theorem scale_symbol {d : Scale.{u}} (h : (word d.val).Prefix (word e.val)) :
    e.atScale (length d.val) := by
  refine ⟨d,rfl,fun i hi => ?_⟩
  have hj : i < (word e.val).len := hi.trans_le h.1
  simp only [Word.sym,if_pos (show i < (word d.val).len from hi),if_pos hj,h.2 i hi]

theorem exponent_lt (h : e.val < f.val) : e.exponent.Below f.exponent := by
  obtain ⟨d,m⟩ := interval_scale h.le
  have he : (word d.val).Prefix (word e.val) :=
    min_prefix (.inr ⟨m.1,le_rfl,fun t l r => m.2.2 t l (r.trans m.2.1)⟩)
  have hf : (word d.val).Prefix (word f.val) :=
    min_prefix (.inl ⟨le_rfl,m.2.1,fun t l r => m.2.2 t (m.1.trans l) r⟩)
  have eq (k) (hk : k < length d.val) : (word e.val).sym k = (word f.val).sym k := by
    simp only [Word.sym,if_pos (show k < (word e.val).len from hk.trans_le he.1),
      if_pos (show k < (word f.val).len from hk.trans_le hf.1),← he.2 _ hk,← hf.2 _ hk]
  have co : ∀ i ≤ length d.val, i ∈ (word e.val).tape e.atScale ↔
      i ∈ (word f.val).tape f.atScale := by
    intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · exact iff_of_true (fun _ => scale_symbol he) (fun _ => scale_symbol hf)
    have hs : e.atScale i ↔ f.atScale i := by
      constructor
      · rintro ⟨a,l,g⟩
        exact ⟨a,l,fun k hk => (g k hk).trans (eq k (hk.trans lt))⟩
      · rintro ⟨a,l,g⟩
        exact ⟨a,l,fun k hk => (g k hk).trans (eq k (hk.trans lt)).symm⟩
    exact ⟨fun u _ => hs.mp (u (lt.trans_le he.1)), fun u _ => hs.mpr (u (lt.trans_le hf.1))⟩
  let j := (word e.val).rank e.atScale (length d.val)
  have hj : (word e.val).atPos e.atScale j = length d.val :=
    Word.at_rank _ _ (fun _ => scale_symbol he)
  refine ⟨j,?_,?_⟩
  · intro k hk
    have l := ((word e.val).increasing e.atScale hk).trans_eq hj
    unfold exponent
    rw [Word.sym_keep,Word.sym_keep,← Word.common _ _ co k l.le]
    exact eq _ l
  · unfold exponent
    rw [Word.sym_keep,Word.sym_keep,← Word.common _ _ co j hj.le,hj]
    classical
    have h₁ : length d.val ≤ length e.val := he.1
    have h₂ : length d.val ≤ length f.val := hf.1
    rw [symbol,symbol,if_neg (Address.left m)]
    rcases m.2.1.eq_or_lt with t|t
    · have l : length d.val < length e.val := by
        apply lt_of_le_of_ne h₁
        intro g
        have a := prefix_unique he (show (word e.val).Prefix (word e.val) from
          ⟨le_rfl,fun _ _ => rfl⟩) g
        exact h.ne (a.symm.trans t)
      rw [if_pos l,if_neg (not_lt.mpr (congrArg length t).ge)]
      decide
    · have l : length d.val < length f.val := by
        apply lt_of_le_of_ne h₂
        intro g
        exact t.ne (prefix_unique hf ⟨le_rfl,fun _ _ => rfl⟩ g)
      have u : Plus f.val (length d.val) :=
        ⟨d.val,t,rfl,le_rfl,t.le,fun z a b => m.2.2 z (m.1.trans a) b⟩
      rw [if_pos l,if_pos u]
      split <;> decide

theorem exponent_compare : e.exponent.Below f.exponent ↔ e.val < f.val := by
  refine ⟨fun h => ?_,exponent_lt⟩
  rcases lt_trichotomy e.val f.val with l|t|l
  · exact l
  · have eq := ext_val t
    subst f
    exact (Word.asymmetric h h).elim
  · exact (Word.asymmetric h (exponent_lt l)).elim

end Scale
end Dissertation.B045
