import SurrealAnalysis.Nested.P2Truncations
import SurrealAnalysis.Passing.Passing
import SurrealAnalysis.Pairs.Counterexamples

/-! §4.1. The longest initial segment with ordinal exponents and
positive integer coefficients agrees with the greatest ordinal truncation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Majorants
open Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta Dissertation.Phase2.Truncations
open Scale (coeff)
open Ordinal _root_.Order
open scoped Classical NaturalOps
local notation "ι" => Ordinal.toSurreal

def IsOrd (x : Surreal.{u}) := ∃ a, x = ι a
def Good (x : Surreal.{u}) (r : ℝ) := IsOrd x ∧ ∃ n : ℕ, 0 < n ∧ r = n
def H (x : Surreal.{u}) := ι (head x)
def nHead (x : Surreal.{u}) := nu (H x)

theorem ord_coeff (a : Ordinal.{u}) (e : Scale.{u}) :
    ∃ n : ℕ, coeff (ι a) e = (n:ℝ) ∧ (0 < n → IsOrd (power e)) := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with h|h
    · rw [← h,emb_zero,coeff_zero]
      exact ⟨0,by simp,by simp⟩
    obtain ⟨b,d,r,g⟩ := last_power _ h
    have t : b < a := lt_of_lt_of_eq (lt_add_of_pos_right _ (opow_pos d omega0_pos)) r.symm
    obtain ⟨n,k,i⟩ := ih b t
    obtain ⟨p,hp⟩ := onto (ι d)
    rw [r,g _ le_rfl,emb_add,← Passing.omega_ordinal,← hp,scale_value,Scale.coeff_add,
      Pi.add_apply,k,single]
    split
    next he =>
      subst p
      exact ⟨n+1,by simp,fun _ => ⟨d,hp⟩⟩
    next => exact ⟨n,add_zero _,i⟩

theorem ord_nonneg (a : Ordinal.{u}) (e : Scale.{u}) : 0 ≤ coeff (ι a) e := by
  obtain ⟨n,t,_⟩ := ord_coeff a e
  exact (Nat.cast_nonneg n).trans_eq t.symm

theorem ord_good {a : Ordinal.{u}} {e : Scale.{u}} (ne : coeff (ι a) e ≠ 0) :
    Good (power e) (coeff (ι a) e) := by
  obtain ⟨n,t,h⟩ := ord_coeff a e
  have p : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [t] at ne)
  exact ⟨h p,n,p,t⟩

theorem ord_prefix (x : Surreal.{u}) : nHead x ≤ (form x).size ∧
    (form x).Initial (nHead x) (H x) := by
  apply truncation_iff_initial.mp
  rcases (cut_iff x (head x)).mp (greatest x).choose_spec.1 with h|⟨e,g⟩
  · unfold H; rw [← h]; exact Truncations.refl _
  exact ⟨e,g⟩

theorem head_sum (x : Surreal.{u}) : (form x).partialSum (nHead x) = H x :=
  ((form x).initial_sum _).unique (ord_prefix x).2

theorem before_head (x : Surreal.{u}) (i : (form x).Ix) (l : i.val < nHead x) :
    Good ((form x).exponent i) ((form x).scalar i) := by
  have t := (ord_prefix x).2.at_index i l
  have k : Good (power ((form x).scale i)) (coeff (H x) ((form x).scale i)) :=
    ord_good (a := head x) (t ▸ (form x).nonzero i)
  rwa [t,Series.index_power] at k

theorem finite_head (x : Surreal.{u}) : nHead x < omega0 := by
  by_contra! h
  let p (n : ℕ) : (form x).Ix :=
    ⟨n,(nat_lt_omega0 n).trans_le (h.trans (ord_prefix x).1)⟩
  choose a ha using (fun n => (before_head x (p n) ((nat_lt_omega0 n).trans_le h)).1)
  obtain ⟨_,⟨n,rfl⟩,k⟩ := wellFounded_lt.has_min (Set.range a) (Set.range_nonempty a)
  apply k _ (Set.mem_range_self (n+1))
  apply toSurreal.lt_iff_lt.mp
  rw [← ha,← ha]
  exact (form x).decreasing (show (↑n : Ordinal.{u}) < ↑(n+1) by exact_mod_cast Nat.lt_succ_self n)

theorem omitted {x : Surreal.{u}} (i : (form x).Ix) (l : i.val = nHead x) :
    ¬Good ((form x).exponent i) ((form x).scalar i) := by
  rintro ⟨⟨a,e⟩,n,p,t⟩
  let b := head x ♯ ((omega0 ^ a) ⨳ (n:Ordinal.{u}))
  have v : (form x).partialSum (succ i.val) = ι b := by
    rw [Series.sum_succ,pure_eq,Series.index_value,e,t,map_natCast,Passing.omega_ordinal,
      l,head_sum,H]
    unfold b
    rw [emb_add,emb_mul,Passing.cast]
  have w := initial_trunc ((form x).initial_sum (succ i.val)) (initial x)
    (succ_le_of_lt i.property)
  rw [v] at w
  obtain ⟨d,g⟩ := w
  have small := le_head (x := x) (a := b) ⟨d.weak,g⟩
  have gt : H x < ι b := by
    rw [← v,Series.sum_succ,l,head_sum,pure_eq,t,map_natCast]
    exact lt_add_of_pos_right _ (mul_pos ((form x).scale i).pos (by exact_mod_cast p))
  exact gt.not_le (toSurreal.monotone small)

theorem longest (x : Surreal.{u}) : IsGreatest
    {v : Ordinal.{u} | v ≤ (form x).size ∧ ∀ i : (form x).Ix, i.val < v →
      Good ((form x).exponent i) ((form x).scalar i)} (nHead x) := by
  refine ⟨⟨(ord_prefix x).1,before_head x⟩,?_⟩
  intro v h
  exact le_of_not_gt fun l => omitted ⟨_,l.trans_le h.1⟩ rfl (h.2 _ l)

theorem exhausted (x : Surreal.{u}) (h : nHead x = nu x) :
    ι (alpha x) = H x ∧ H x = x := by
  have e : H x = x := (head_sum x).symm.trans (by rw [h,form_sum])
  exact ⟨by rw [← e]; simp only [H,fixed,head_ord],e⟩

end Dissertation.Phase2.Majorants
