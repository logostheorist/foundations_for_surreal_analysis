import SurrealAnalysis.Runs.Reflection

/-! Recover the exponent index from an arbitrary intermediate prefix. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length)
namespace Address

theorem common_prefix {a b c : Word.{u}} (g : a.Prefix c) (h : b.Prefix c)
    (l : a.len ≤ b.len) : a.Prefix b :=
  ⟨l,fun i hi => (g.2 i hi).trans (h.2 i (hi.trans_le l)).symm⟩

end Address

namespace Scale
variable {d e : Scale.{u}} {x y t : Surreal.{u}} {i : Ordinal.{u}}

theorem nat_prefix (p : (word e.val).Prefix (word t)) (l : 0 < t)
    (g : ¬ Dom t e.val) (n : ℕ) :
    (word (n*e.val)).Prefix (word t) := by
  have bound (m : ℕ) : m*e.val < t := by
    by_contra! h
    exact g ⟨m,by rw [abs_of_pos e.pos,abs_of_pos l]; exact h⟩
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact min_prefix (.inl ⟨le_rfl,l.le,fun _ _ _ => by
      rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _⟩)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    have k := bound (n+1)
    rw [Nat.cast_succ,add_mul,one_mul] at k
    obtain ⟨z,u,v,w⟩ := separator k.le
    have eq : n*e.val+e.val = z := by
      rcases u.eq_or_lt with h|h
      · exact h
      rcases above_add h ⟨u,le_rfl,fun _ a b => w _ a (b.trans v)⟩ with
        ⟨r,a,b,c⟩|⟨r,a,b,c⟩
      · exact ((not_le_of_gt a) ((min_left ih (bound n).le).2.2 _ b.le
          (by linarith only [e.pos,c,v]))).elim
      · have j : e.val < t := by simpa using bound 1
        exact ((not_le_of_gt a) ((min_left p j.le).2.2 _ b.le
          (by linarith only [mul_nonneg (Nat.cast_nonneg n) e.pos.le,c,v]))).elim
    exact min_prefix (.inl ⟨le_rfl,k.le,fun _ a b => (congrArg length eq).le.trans (w _ a b)⟩)

theorem no_foreign (h : (word d.val).Prefix (word t))
    (p : 0 < t) (a : Dom t e.val) (b : Dom e.val t) (ne : d ≠ e) :
    (word d.val).Prefix (word e.val) ∧ length d.val < length e.val := by
  have k := e.simplest p a b
  suffices l : length d.val < length e.val from ⟨common_prefix h k l.le,l⟩
  by_contra! l
  have ed := common_prefix k h l
  rcases lt_trichotomy d.val e.val with m|m|m
  · have r := smaller m
    obtain ⟨n,u⟩ := b
    have v : d.val < e.part n := by simpa only [abs_of_pos d.pos] using tiny_part r n
    have j := prefix_gt (part_prefix ed d.pos r n) h v
    rw [abs_of_pos p,abs_of_pos e.pos] at u
    have c : (n : Surreal.{u}) < 2^n := by exact_mod_cast Nat.lt_two_pow n
    exact (not_le_of_gt (((mul_le_mul_of_nonneg_left j.le (Nat.cast_nonneg n)).trans_lt
      (mul_lt_mul_of_pos_right c (e.part_pos n))).trans_eq (e.part_bound n))) u
  · exact ne (ext_val m)
  · obtain ⟨n,u⟩ := a
    rw [abs_of_pos p,abs_of_pos e.pos] at u
    have v : n*e.val < d.val := lt_of_not_ge fun w => smaller m
      ⟨n,by rw [abs_of_pos d.pos,abs_of_pos e.pos]; exact w⟩
    exact (not_le_of_gt (prefix_lt (nat_prefix ed d.pos (smaller m) n) h v)) u

theorem branch_of_prefix (g : (word d.val).Prefix (word e.val))
    (l : length d.val < length e.val) :
    ∃ i < e.exponent.len, d.exponent.branch e.exponent i := by
  have m : Matches (word e.val) (length d.val) d.val := by
    refine ⟨rfl,fun j hj => ?_⟩
    rw [Word.sym,Word.sym,if_pos (show j < (word d.val).len from hj),
      if_pos (show j < (word e.val).len from hj.trans l),g.2 _ hj]
  refine ⟨_,?_,exponent_branch m l.le⟩
  exact (Word.rank_iff _ _ _ _).mpr (((word e.val).at_rank e.atScale
    (fun _ => ⟨d,m⟩)).trans_lt l)

theorem encountered (h : e ∈ active x) (g : At x e d y) (ne : d ≠ e) :
    ∃ i < e.exponent.len, d.exponent.branch e.exponent i ∧ keepSign x e i := by
  have nz : y ≠ head x e := by
    intro eq
    have s := g.2.2
    rw [eq,sub_self] at s
    exact d.strict.zero s
  have a := d.simplest (abs_pos.mpr (sub_ne_zero.mpr nz))
    ((Dom.of_le (abs_abs _).le).trans g.2.1) (g.2.2.trans (Dom.of_le (abs_abs _).ge))
  have t := chain_prefix a (displacement g.1 nz)
  obtain ⟨p,l⟩ := no_foreign t (abs_pos.mpr h)
    ((Dom.of_le (abs_abs _).le).trans (size_of_term x e))
    ((term_dom h).trans (Dom.of_le (abs_abs _).ge)) ne
  obtain ⟨i,hi,b⟩ := branch_of_prefix p l
  exact ⟨i,hi,b,(survives_iff h b hi).mpr ⟨y,g⟩⟩

end Scale
end Dissertation.B045
