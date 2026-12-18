import SurrealAnalysis.Passing.Passage
import SurrealAnalysis.Passing.SingleOrbit
import SurrealAnalysis.Prefixes.P2LastCoefficient

/-! Addendum 2. Supply real-coefficient and stopping-predicate instances
of the passing theorems over the actual surreal quotient. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal)
open Dissertation.ChainReview
local notation "ι" => Ordinal.toSurreal
variable {x y z : Surreal.{u}} {p q r : Pair.{u}}
open B045 B047 NormalForm Majorants Cuesta
open Scale (coeff term)
open Passing (Index leadingPair)
open scoped NaturalOps

theorem coefficient_test (h : Index x y) :
    x < omegaMap y ↔ (leadingPair x y).2 < 1 ∨
    ((leadingPair x y).2 = 1 ∧ x - omegaMap y * real (leadingPair x y).2 < 0) := by
  let d := (onto y).choose
  have a : Above d x d.val := above_mem.mpr (d.weak.sub h.1 (Dom.refl _))
  have eq : (leadingPair x y).2 = coeff x d := rfl
  rw [eq,show omegaMap y = d.val from rfl]
  constructor
  · intro l
    have k := monotone_coeff a l.le
    rw [Scale.coeff_one] at k
    rcases k.eq_or_lt with e|e
    · exact .inr ⟨e,by rw [e,map_one,mul_one];exact sub_neg.mpr l⟩
    exact .inl e
  rintro (g|⟨g,u⟩)
  · exact compare_coeff a (g.trans_eq (Scale.coeff_one _).symm)
  rw [g,map_one,mul_one] at u
  exact sub_neg.mp u

theorem ordinal_run (p : 0 < x) (h : Index x y) (hd : head x = 0) {n : Ordinal.{u}}
    (l : y = ι n) : alpha x = omega0 ^ n * ⌈(leadingPair x y).2⌉₊ := by
  let d := (onto y).choose
  have eq : power d = y := (onto y).choose_spec
  have t : d.val = ι (omega0 ^ n) := by rw [← Passing.omega_ordinal,← l,← eq,scale_value]
  have a : Above d x 0 := above_mem.mpr (by rw [_root_.sub_zero]; exact h.1)
  have pos : 0 < coeff x d :=
    lt_of_le_of_ne (by simpa only [coeff_zero] using (monotone_coeff (e := d) (fun f u => (a f u).symm) p.le)) (Ne.symm (Passing.leading_ne_zero h))
  have z : H x = 0 := by rw [H,hd,emb_zero]
  have bad : ¬Good (power d) (coeff x d) := by
    rintro ⟨_,k,hk,r⟩
    have tr : Tr x (omega0 ^ n ⨳ k) := by
      refine ⟨d.strict,?_⟩
      have m := Cuesta.term_eq x d
      rw [term,d.weak.trunc_zero h.1,_root_.sub_zero,r,t,map_natCast] at m
      rw [emb_mul,Passing.cast,m]
    have small := le_head tr
    rw [hd] at small
    have t' := nmul_lt_nmul_of_pos_left (show (0:Ordinal.{u}) < k by exact_mod_cast hk)
      (opow_pos n omega0_pos)
    rw [nmul_zero] at t'
    exact t'.not_le small
  have q := round_coeff (x := x) (e := d) (by rwa [z]) (by intros;rw [z,coeff_zero])
    pos ⟨n,eq.trans l⟩ bad
  rw [hd,zero_nadd,eq,l,fixed,ceil_real] at q
  have power_nat (k : ℕ) : omega0 ^ n ⨳ (k:Ordinal.{u}) = omega0 ^ n * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,nmul_add_one,ih,PureLengths.principal_increment
        (opow_pos _ omega0_pos).ne' (principal_natural _) (dvd_mul_right _ _),mul_add,mul_one]
  exact q.trans (power_nat _)

def RealInput (x : Surreal.{u}) := ∃ r : ℝ, x = real r

theorem passing_four (b a : Surreal.{u}) :
    ∃! n, Passing.Iteration.Greatest RealInput b a n :=
  Passing.Iteration.passing_four _ b a

end Dissertation.Phase2.Reduction
