import SurrealAnalysis.Majorants.P2MajorantSharp
import SurrealAnalysis.Pairs.P2PairWitnesses

/-! §4.2. Ordinary principal ordinals in the definitions.
Natural operations for ordinal arguments to the surd. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B049 Dissertation.B060 Dissertation.SurdReview
open Dissertation.Phase2.Cuesta
open Ordinal _root_.Order
open scoped NaturalOps
local notation "ι" => Ordinal.toSurreal

def Gamma (a : Ordinal.{u}) := IsLimit a ∧ Principal (· + ·) a
def Delta (a : Ordinal.{u}) := IsLimit a ∧ Principal (· * ·) a
def Epsilon (a : Ordinal.{u}) := IsLimit a ∧ omega0 ^ a = a

def same (a b : Ordinal.{u}) := leading a = leading b

theorem equivalent : Equivalence same.{u} :=
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

theorem zero_class (a : Ordinal.{u}) : same a 0 ↔ a = 0 := by
  unfold same
  rw [(leading_zero 0).mpr rfl,leading_zero]

theorem least_monomial (a : Ordinal.{u}) : IsLeast {b | same a b} (leading a) :=
  ⟨(principal_fixed (head_principal a)).symm,fun b h =>
    (show leading a = leading b from h).trans_le (leading_le_self _)⟩

theorem ordinal_prefix (a b : Ordinal.{u}) :
    Dissertation.B025.Extends (ι a) (ι b) ↔ a ≤ b := by
  constructor
  · intro h
    simpa only [length_ordinal] using (show length (ι a) ≤ length (ι b) from h.1)
  intro h
  have l : length (ι a) ≤ length (ι b) := by rwa [length_ordinal,length_ordinal]
  refine ⟨l,?_⟩
  intro i g
  have p := ordinal_plus a i g
  have q := ordinal_plus b i (g.trans_le l)
  rw [Word.sym,if_pos g] at p
  rw [Word.sym,if_pos (show i < (Address.word (ι b)).len from g.trans_le l)] at q
  split at p <;> split at q <;> simp_all

theorem simplest (a b : Ordinal.{u}) (h : same a b) :
    Dissertation.B025.Extends (ι (leading a)) (ι b) :=
  (ordinal_prefix _ _).mpr ((least_monomial a).2 h)

theorem finite_surd {a : Ordinal.{u}} (p : 0 < a) (l : a < omega0) : leading a = 1 := by
  rw [leading,if_neg p.ne',log_eq_zero l,opow_zero]

theorem codomain (a : Ordinal.{u}) : leading a = 0 ∨ leading a = 1 ∨ Gamma (leading a) := by
  rcases (Ordinal.zero_le a).eq_or_lt with h|h
  · exact .inl ((leading_zero _).mpr h.symm)
  rcases lt_or_ge a omega0 with l|l
  · exact .inr (.inl (finite_surd h l))
  have t : omega0 ≤ leading a := by
    have q := leading_mono l
    rwa [show leading (omega0:Ordinal.{u}) = omega0 by simpa using leading_power (1:Ordinal.{u})] at q
  have g : Principal (· + ·) (leading a) := fun i j p q =>
    (add_le_nadd i j).trans_lt (head_principal _ p q)
  exact .inr (.inr ⟨isLimit_of_principal_add (one_lt_omega0.trans_le t) g,g⟩)

theorem leading_sum (a b : Ordinal.{u}) :
    leading (a ♯ b) = max (leading a) (leading b) := by
  have u := rho_add (ι a) (ι b)
  rw [← emb_add,rho,rho,rho,length_ordinal,length_ordinal,length_ordinal] at u
  exact u.antisymm (max_le (leading_mono le_self_nadd)
    (leading_mono ((show b ≤ b ♯ a from le_self_nadd).trans_eq (nadd_comm _ _))))

theorem surdvalue (a b : Ordinal.{u}) :
    (leading a = 0 ↔ a = 0) ∧ leading (a ⨳ b) = leading a ⨳ leading b ∧
      leading (a ♯ b) ≤ leading a ♯ leading b := by
  refine ⟨leading_zero _,leading_product _ _,?_⟩
  rw [leading_sum]
  exact max_le le_self_nadd (by rw [nadd_comm];exact le_self_nadd)

theorem natural_powers (a b : Ordinal.{u}) :
    (omega0 ^ a) ⨳ (omega0 ^ b) = omega0 ^ (a ♯ b) := by
  apply toSurreal.injective
  rw [emb_mul,← Passing.omega_ordinal,← Passing.omega_ordinal,← Passing.omega_ordinal,
    emb_add,omega_add]

theorem delta_form {a : Ordinal.{u}} (h : Delta a) :
    ∃ d : Ordinal.{u}, a = omega0 ^ (omega0 ^ d) := by
  rcases principal_mul_iff_le_two_or_omega0_opow_opow.mp h.2 with g|⟨d,e⟩
  · exact ((nat_lt_omega0 2).not_le (by simpa using (omega0_le_of_isLimit h.1).trans g)).elim
  exact ⟨d,e.symm⟩

theorem delta_product {a : Ordinal.{u}} (h : Delta a)
    {x y : Surreal.{u}} (hx : rho x < a) (hy : rho y < a) : rho (x*y) < a := by
  obtain ⟨d,rfl⟩ := delta_form h
  apply (B052.surd_product x y).trans_lt
  unfold rho at hx hy ⊢
  unfold leading at hx hy ⊢
  split_ifs at hx hy ⊢
  all_goals try rw [zero_nmul]; exact opow_pos _ omega0_pos
  all_goals try rw [nmul_zero]; exact opow_pos _ omega0_pos
  rw [natural_powers]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr
    (principal_natural d ((opow_lt_opow_iff_right one_lt_omega0).mp hx)
      ((opow_lt_opow_iff_right one_lt_omega0).mp hy))

theorem delta_closed {a : Ordinal.{u}} (h : Delta a)
    {x y : Surreal.{u}} (hx : length x < a) (hy : length y < a) : length (x*y) < a := by
  obtain ⟨d,rfl⟩ := delta_form h
  exact below_power.mp (delta_product h (below_power.mpr hx) (below_power.mpr hy))

theorem irreducible_sum {x y z : Surreal.{u}} (h : rho y < rho x) (g : rho z < rho x) :
    y+z ≠ x := fun e => ((rho_add y z).trans_lt (max_lt h g)).ne (congrArg rho e)

theorem irreducible_product {x y z : Surreal.{u}} (d : Delta (rho x))
    (h : rho y < rho x) (g : rho z < rho x) : y*z ≠ x :=
  fun e => (delta_product d h g).ne (congrArg rho e)

theorem weak_surd (x y : Surreal.{u}) :
    rho (x*y) ≤ omega0 ⨳ (rho x ⨳ rho x) ⨳ (rho y ⨳ rho y) :=
  weak_from_terms x y (fun e _ => B052.collected_surd x y e)

end Dissertation.Phase2.Measures
