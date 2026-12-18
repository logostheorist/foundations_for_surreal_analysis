import SurrealAnalysis.Pairs.GlobalCounts

/-! The scale tree is full. Realize the Conway cut by taking a scale
above every finite multiple of each lower option and below every
dyadic subdivision of each upper option. -/
noncomputable section
universe u
namespace Dissertation.B045
open SetTheory Address Ordinal
open Dissertation.B060 (length length_eq_numericBirthday)

theorem interpolate {I J : Type u} (a : I → Surreal.{u}) (b : J → Surreal.{u})
    (h : ∀ i j, a i < b j) :
    ∃ t, (∀ i, a i < t) ∧ ∀ j, t < b j := by
  choose l hl _ using fun i => length_eq_numericBirthday (a i)
  choose r hr _ using fun j => length_eq_numericBirthday (b j)
  let p : PGame.{u} := ⟨I,J,fun i => (l i).val,fun j => (r j).val⟩
  have hp : p.Numeric := by
    refine PGame.Numeric.mk (x := p) (fun i j => ?_) (fun i => (l i).property)
      (fun j => (r j).property)
    have u := h i j
    rw [← hl,← hr] at u; exact u
  refine ⟨Surreal.mk p hp,fun i => ?_,fun j => ?_⟩
  · rw [← hl]; exact Surreal.mk_moveLeft_lt_mk hp i
  · rw [← hr]; exact Surreal.mk_lt_mk_moveRight hp j

namespace Scale
theorem between_scales {I J : Type u} (a : I → Scale.{u}) (b : J → Scale.{u})
    (h : ∀ i j, (a i).val < (b j).val) :
    ∃ e : Scale.{u}, (∀ i, (a i).val < e.val) ∧ ∀ j, e.val < (b j).val := by
  let L : Option (I × ℕ) → Surreal.{u}
    | none => 0
    | some (i,n) => n*(a i).val
  let R : J × ℕ → Surreal.{u} := fun p => (b p.1).part p.2
  have lr : ∀ i j, L i < R j := by
    rintro (_|⟨i,n⟩) ⟨j,m⟩
    · exact (b j).part_pos m
    · have u := (a i).grid_weak 0 n
      simp only [Int.cast_natCast,part_zero] at u
      exact (le_abs_self _).trans_lt (tiny_part (nest (h i j) _ u) m)
  obtain ⟨t,l,r⟩ := interpolate L R lr
  have p : 0 < t := l none
  obtain ⟨e,u,v⟩ := exists_scale p.ne'
  refine ⟨e,fun i => ?_,fun j => ?_⟩
  · by_contra! k
    obtain ⟨n,w⟩ := u.trans (Dom.of_le (y := (a i).val) (by
      rw [abs_of_pos e.pos,abs_of_pos (a i).pos]; exact k))
    rw [abs_of_pos p,abs_of_pos (a i).pos] at w
    exact (not_lt_of_ge w) (l (some (i,n)))
  · by_contra! k
    have s : (b j).strict.mem t := confined fun n => by rw [abs_of_pos p]; exact r (j,n)
    exact s ((Dom.of_le (by rw [abs_of_pos (b j).pos,abs_of_pos e.pos]; exact k)).trans v)

theorem branch_lt {a b : Word.{u}} {i} (h : a.branch b i) (s : b.sym i = 2) :
    a.Below b := ⟨i,h.2,by rw [Word.end_at h.1,s]; decide⟩

theorem branch_plus {a b : Word.{u}} {i} (h : a.branch b i) (s : a.Below b) :
    b.sym i = 2 := by
  have r : i < b.len := by
    by_contra! l
    obtain ⟨k,_,g⟩ := s
    rcases lt_or_ge k i with r|r
    · exact g.ne (h.2 k r)
    simp [Word.sym,h.1,not_lt.mpr r,not_lt.mpr (l.trans r)] at g
  exact (Word.colors _ _ r).resolve_left (fun q => Word.asymmetric s (Word.minus_lt h q))

theorem realise (w : Word.{u}) (i : Ordinal.{u}) (hi : i ≤ w.len) :
    ∃ e : Scale.{u}, e.exponent.branch w i := by
  induction i using Ordinal.induction with
  | h i ih =>
    let r := typein (α := i.toType) (· < ·)
    have hr (j : i.toType) : r j < i := typein_lt_self j
    choose f hf using fun j => ih (r j) (hr j) ((hr j).le.trans hi)
    let L := {j : i.toType // w.sym (r j) = 2}
    let R := {j : i.toType // w.sym (r j) = 0}
    obtain ⟨t,u,v⟩ := between_scales (fun j : L => f j.val) (fun j : R => f j.val)
      (fun a b => exponent_compare.mp (Address.trans (branch_lt (hf _) a.property)
        (Word.minus_lt (hf _) b.property)))
    let S := {e : Scale.{u} | (∀ j : L, (f j.val).val < e.val) ∧
      (∀ j : R, e.val < (f j.val).val)}
    have ne : ((fun e : Scale => length e.val) '' S).Nonempty := ⟨_,t,⟨u,v⟩,rfl⟩
    obtain ⟨e,⟨l,g⟩,m⟩ := csInf_mem ne
    have same (k) (hk : k < i) : e.exponent.sym k = w.sym k := by
      induction k using Ordinal.induction with
      | h k prev =>
        obtain ⟨j,rfl⟩ := typein_surj (α := i.toType) (· < ·)
          (show k < type (α := i.toType) (· < ·) by rw [type_toType]; exact hk)
        have b : (f j).exponent.branch e.exponent (r j) :=
          ⟨(hf j).1,fun t h => ((hf j).2 t h).trans (prev _ h (h.trans hk)).symm⟩
        rcases Word.colors w (r j) ((hr j).trans_le hi) with p|p
        · exact (Word.lt_branch b (exponent_lt (g ⟨j,p⟩))).trans p.symm
        · exact (branch_plus b (exponent_lt (l ⟨j,p⟩))).trans p.symm
    refine ⟨e,le_antisymm ?_ ?_,same⟩
    · by_contra! h
      obtain ⟨d,b,s⟩ := e.has_branch h
      have a (j : i.toType) : (f j).exponent.branch d.exponent (r j) :=
        ⟨(hf j).1,fun t u => ((hf j).2 t u).trans (((b.2 t (u.trans (hr j))).trans
          (same t (u.trans (hr j)))).symm)⟩
      have z (j : i.toType) := (b.2 _ (hr j)).trans (same _ (hr j))
      have hd : d ∈ S := ⟨fun j => exponent_compare.mp
        (branch_lt (a _) ((z _).trans j.property)),fun j => exponent_compare.mp
        (Word.minus_lt (a _) ((z _).trans j.property))⟩
      exact (not_le_of_gt s) (m.le.trans (csInf_le' ⟨d,hd,rfl⟩))
    · by_contra! h
      exact Word.sign_ne_end (h.trans_le hi) ((same _ h).symm.trans (Word.end_at rfl))

end Scale
end Dissertation.B045
