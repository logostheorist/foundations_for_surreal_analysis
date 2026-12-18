import SurrealAnalysis.NormalForms.P2CuestaGrid
import SurrealAnalysis.Gaps.P2CuestaCompletion
import SurrealAnalysis.Limits.P2CuestaApproach

/-! §2.4. The omega power of an original Conway section.
The exponent is never sent through analytic projection. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview
variable {G H : Sides.{u}} {a b x y : Surreal.{u}}

def SectionGap (G : Sides.{u}) := Separated G ∧ Exhaustive G

def gapPower (G : Sides.{u}) : Sides.{u} :=
  ⟨{x | x ≤ 0 ∨ ind x ∈ G.L}, {x | 0 < x ∧ ind x ∈ G.R}⟩

def gapPowerOptions (G : Sides.{u}) : Sides.{u} :=
  ⟨insert 0 {x | ∃ a ∈ G.L, ∃ r : ℝ, 0 < r ∧ omegaMap a * real r = x},
    {x | ∃ b ∈ G.R, ∃ r : ℝ, 0 < r ∧ omegaMap b * real r = x}⟩

theorem SectionGap.lower (g : SectionGap G) (h : y ∈ G.L) (p : x ≤ y) : x ∈ G.L :=
  (g.2 x).resolve_right fun r => (g.1 _ h _ r).not_le p

theorem SectionGap.upper (g : SectionGap G) (h : x ∈ G.R) (p : x ≤ y) : y ∈ G.R :=
  (g.2 y).resolve_left fun l => (g.1 _ l _ h).not_le p

theorem power_section (g : SectionGap G) : SectionGap (gapPower G) := by
  constructor
  · rintro x hx y ⟨p,r⟩
    rcases le_or_gt x 0 with l|l
    · exact l.trans_lt p
    have b := g.1 _ (hx.resolve_left l.not_le) _ r
    exact lt_of_not_ge fun k =>
      b.not_le ((ind_le_ind p.ne' l.ne').mpr (posDom p.le k))
  · intro x
    rcases le_or_gt x 0 with l|l
    · exact .inl (.inl l)
    exact (g.2 (ind x)).imp Or.inr fun h => ⟨l,h⟩

theorem real_index {r : ℝ} (hr : 0 < r) : ind (real.{u} r) = 0 := by
  have p := real_strict.{u} hr
  rw [map_zero] at p
  rw [ind_eq_iff p.ne',om_zero]
  have k := scaled_dom unitScale.{u} hr.ne'
  rw [unit_val,one_mul] at k
  exact ⟨real_dom r,k⟩

theorem scaled_index (a : Surreal.{u}) {r : ℝ} (hr : 0 < r) :
    0 < omegaMap a * real r ∧ ind (omegaMap a * real r) = a := by
  have p := real_strict.{u} hr
  rw [map_zero] at p
  exact ⟨mul_pos (omega_pos _) p,by
    rw [ind_mul (omega_pos _).ne' p.ne',ind_omega,real_index hr,add_zero]⟩

theorem power_formula (g : SectionGap G) : close (gapPowerOptions G) = gapPower G := by
  have f := power_section g
  apply sides_ext
  · intro x
    constructor
    · rintro ⟨y,h,l⟩
      apply f.lower _ l
      rcases h with rfl|⟨a,p,r,hr,rfl⟩
      · exact .inl le_rfl
      exact .inr ((scaled_index a hr).2.symm ▸ p)
    · intro h
      rcases le_or_gt x 0 with p|p
      · exact ⟨0,.inl rfl,p⟩
      obtain ⟨n,l⟩ := (ind_spec p.ne').1
      rw [abs_of_pos p,abs_of_pos (omega_pos _)] at l
      refine ⟨_,.inr ⟨_,h.resolve_left p.not_le,(n:ℝ)+1,by positivity,rfl⟩,?_⟩
      rw [map_add,map_natCast,map_one,mul_comm]
      exact l.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (omega_pos _).le)
  · intro x
    constructor
    · rintro ⟨_,⟨a,p,r,hr,rfl⟩,l⟩
      exact f.upper ⟨(scaled_index a hr).1,(scaled_index a hr).2.symm ▸ p⟩ l
    · rintro ⟨p,h⟩
      obtain ⟨n,l⟩ := (ind_spec p.ne').2
      rw [abs_of_pos p,abs_of_pos (omega_pos _)] at l
      refine ⟨_,⟨_,h,1/((n:ℝ)+1),by positivity,rfl⟩,?_⟩
      rw [map_div₀,map_add,map_natCast,map_one,← mul_div_assoc,mul_one,
        div_le_iff₀ (by positivity : (0:Surreal.{u}) < n+1),mul_comm]
      exact l.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le p.le)

theorem power_on : gapPower onCut.{u} = onCut :=
  sides_ext (fun _ => iff_of_true (.inr trivial) trivial) (fun _ =>
    ⟨fun h => h.2,fun h => False.elim h⟩)

theorem power_off : gapPower off.{u} = lowerBank 0 :=
  sides_ext (fun _ => ⟨fun h => h.resolve_right (fun k => k),Or.inl⟩)
    (fun _ => ⟨And.left,fun p => ⟨p,trivial⟩⟩)

theorem section_lower_bank (a : Surreal.{u}) : SectionGap (lowerBank a) :=
  ⟨fun _ h _ k => (show _ ≤ a from h).trans_lt k,fun x => le_or_gt x a⟩

theorem section_upper_bank (a : Surreal.{u}) : SectionGap (upperBank a) :=
  ⟨fun _ h _ k => (show _ < a from h).trans_le k,fun x => lt_or_ge x a⟩

theorem power_infinity : gapPower (lowerBank (0 : Surreal.{u})) = infinityCut := by
  apply sides_ext
  · intro x
    constructor
    · rintro (l|l)
      · exact ⟨0,by simpa using (show x ≤ 0 from l)⟩
      apply (infinity_gap.2.1 _).resolve_right
      intro h
      have p : 0 < x := by simpa using h 0
      exact ((infinite_iff p).mp h).not_le l
    · intro h
      rcases le_or_gt x 0 with p|p
      · exact .inl p
      exact .inr (le_of_not_gt fun g =>
        (infinity_gap.1 _ h _ ((infinite_iff p).mpr g)).false)
  · intro x
    exact ⟨fun h => (infinite_iff h.1).mpr h.2,fun h =>
      have p : 0 < x := by simpa using h 0
      ⟨p,(infinite_iff p).mp h⟩⟩

theorem infinity_formula : close (gapPowerOptions (lowerBank (0 : Surreal.{u}))) = infinityCut :=
  (power_formula (section_lower_bank 0)).trans power_infinity

theorem projection_changes_power : gapPower (lowerBank (0 : Surreal.{u})) ≠ strict (omegaMap 0) := by
  rw [power_infinity,om_zero]
  intro h
  have t : (1 : Surreal.{u}) ∈ infinityCut.L := ⟨1,by simp⟩
  rw [h] at t
  exact lt_irrefl (1 : Surreal.{u}) t

end Dissertation.Phase2.Cuesta
