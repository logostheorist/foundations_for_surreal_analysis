import SurrealAnalysis.NormalForms.P2CuestaScales

/-! The omega-map cut, with uniformity on arbitrary presentations. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B025 Dissertation.SurdReview Dissertation.CutReview
variable {x y z t : Surreal.{u}} {A : Sides.{u}}

def omegaSides (A : Sides.{u}) : Sides.{u} :=
  ⟨insert 0 {p | ∃ z ∈ A.L, ∃ n : ℕ, omegaMap z * n = p},
    {p | ∃ z ∈ A.R, ∃ n : ℕ, omegaMap z / 2^n = p}⟩

theorem no_omega_dom (h : x < y) : ¬ Dom (omegaMap y) (omegaMap x) :=
  mt omega_dom.mp h.not_le

theorem omega_multiple_lt (h : x < y) (n : ℕ) : omegaMap x * n < omegaMap y := by
  apply lt_of_not_ge
  intro g
  exact no_omega_dom h ⟨n,by rw [abs_of_pos (omega_pos _),abs_of_pos (omega_pos _),mul_comm]; exact g⟩

theorem omega_div_lt (h : x < y) (n : ℕ) : omegaMap x < omegaMap y / 2^n := by
  rw [lt_div_iff₀ (by positivity : (0 : Surreal.{u}) < 2^n)]
  simpa using omega_multiple_lt h (2^n)

theorem omega_between (h : Between A y) : Between (omegaSides A) (omegaMap y) := by
  constructor
  · rintro _ (rfl|⟨z,l,n,rfl⟩)
    · exact omega_pos y
    exact omega_multiple_lt (h.1 _ l) n
  · rintro _ ⟨z,r,n,rfl⟩
    exact omega_div_lt (h.2 _ r) n

theorem omega_test (h : Between (omegaSides A) t) : 0 < t ∧ Between A (ind t) := by
  have p : 0 < t := h.1 _ (Set.mem_insert _ _)
  refine ⟨p,?_,?_⟩
  · intro a l
    by_contra! k
    obtain ⟨n,v⟩ := (ind_le_iff p.ne').mp k
    rw [abs_of_pos p,abs_of_pos (omega_pos _),mul_comm] at v
    exact (h.1 _ (.inr ⟨a,l,n,rfl⟩)).not_le v
  · intro b r
    by_contra! k
    obtain ⟨n,v⟩ := (le_ind_iff p.ne').mp k
    rw [abs_of_pos p,abs_of_pos (omega_pos _),mul_comm] at v
    have f := h.2 _ ⟨b,r,n,rfl⟩
    rw [lt_div_iff₀ (by positivity : (0 : Surreal.{u}) < 2^n)] at f
    have g : (n:Surreal.{u}) < 2^n := by exact_mod_cast Nat.lt_two_pow n
    exact f.not_le (v.trans (mul_le_mul_of_nonneg_left g.le p.le))

theorem omega_uniform (h : Presents A y) : Presents (omegaSides A) (omegaMap y) := by
  apply ehrlich.mpr
  refine ⟨omega_between h.1,fun t w => ?_⟩
  obtain ⟨p,k⟩ := omega_test w
  exact chain_prefix (omega_prefix (simplest h k)) (omega_first p (ind_spec p.ne'))

theorem omega_canonical (y : Surreal.{u}) :
    Presents (omegaSides (canonical y)) (omegaMap y) := omega_uniform (canonical_presents y)

theorem omega_small (A : Sides.{u}) [Small.{u} A.L] [Small.{u} A.R] :
    Small.{u} (omegaSides A).L ∧ Small.{u} (omegaSides A).R := by
  let l : (A.L × ℕ) → Surreal.{u} := fun p => omegaMap p.1 * p.2
  let r : (A.R × ℕ) → Surreal.{u} := fun p => omegaMap p.1 / 2^p.2
  have left : (omegaSides A).L = insert 0 (Set.range l) := by
    ext z
    constructor
    · rintro (h|⟨x,h,n,w⟩)
      · exact .inl h
      exact .inr ⟨(⟨x,h⟩,n),w⟩
    · rintro (h|⟨⟨x,n⟩,w⟩)
      · exact .inl h
      exact .inr ⟨x,x.property,n,w⟩
  have right : (omegaSides A).R = Set.range r := by
    ext z
    exact ⟨fun ⟨x,h,n,w⟩ => ⟨(⟨x,h⟩,n),w⟩,fun ⟨⟨x,n⟩,w⟩ => ⟨x,x.property,n,w⟩⟩
  rw [left,right]
  exact ⟨inferInstance,inferInstance⟩

end Dissertation.Phase2.Cuesta
