import SurrealAnalysis.Paths.P2BMSeparator

/-! B233. Separate the uniform bound on prederivatives at hits from
the order type of the collected support. The hit depth may be unbounded. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue
open Ordinal Signs.Facts
open scoped NaturalOps
variable {x y : Surreal.{u}} {i : Ordinal.{u}}

def HitBound : Prop := ∀ (y : Surreal.{u}) (j : Ordinal.{u}), length y < eps j →
  ∃ b < eps j, ∀ (P : Branch y) (n : ℕ), Atom (P.val n) → length (preBM (P.val n)) < b

theorem values_short (hits : HitBound.{u}) (hx : length x < eps i) :
    ∃ b < eps i, ∀ P : Branch x, length (value preBM P) < b := by
  obtain ⟨a,ha,h⟩ := path_terms h_step hx
  obtain ⟨b,hb,t⟩ := hits x i hx
  let d := max a b
  have room : d ≤ towerBound d :=
    (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)
  refine ⟨towerBound d,(tower_mono (max_lt ha hb)).trans_eq
    (epsilon_tower (eps_omega_fixed _)),fun P => ?_⟩
  have o : length (1 : Surreal.{u}) < towerBound d := length_one.trans_lt (tower_one _)
  have prod : ∀ n : ℕ, length (∏ j ∈ Finset.range n, P.val j) < towerBound d := by
    intro n
    induction n with
    | zero => simpa using o
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact tower_mul ih ((h P n).trans_le ((le_max_left _ _).trans room))
  rw [value]
  split
  next hit => exact tower_mul (prod _) ((t P _ hit.choose_spec).trans_le
    ((le_max_right _ _).trans room))
  next => rw [length_zero]; exact zero_lt_one.trans (tower_one d)

theorem collect_short {b : Ordinal.{u}} (hb : b < eps i) (hs : nu x < eps i)
    (h : ∀ e ∈ Scale.active x, length e.val < b) : length x < eps i := by
  have f : Principal (· ⨳ ·) (eps i) := by
    have r : Principal (· ⨳ ·) (towerBound (eps i)) := natural_principal _
    rwa [epsilon_tower (eps_omega_fixed _)] at r
  apply lt_of_le_of_lt (support_length x (omega0 ^ b) ?_) (f hs (omega_room hb))
  intro e m
  rw [term_eq]
  exact real_multiple ((h e m).trans_le (right_le_opow _ one_lt_omega0)) _

variable (p : RespectsPrefixes (expRelated candidate.{u}))

def SupportBound : Prop := ∀ r, IsRank (Strict (expRelated candidate.{u})) r →
  ∀ (y : Surreal.{u}) (j : Ordinal.{u}), r y < eps j → nu (derivative p y) < eps j

theorem preserves (hits : HitBound.{u}) (supp : SupportBound p)
    (hx : length x < eps i) : length (derivative p x) < eps i := by
  obtain ⟨r,hr,_⟩ := prefix_rank p
  obtain ⟨b,hb,h⟩ := values_short hits hx
  apply collect_short hb (supp r hr _ _ ((birthday_bound p hr _).trans_lt hx))
  intro e m
  obtain ⟨P,t⟩ := Summation.mem_union.mp ((Summation.total_spec (path_family p x)).1 m)
  rw [← scale_value e]
  exact (scale_shorter (e.nonzero_iff.mp t)).trans_lt (h P)

theorem both_zero (hits : HitBound.{u}) (supp : SupportBound p) :
    BVR (derivative p) = 0 ∧ VR (derivative p) = 0 :=
  Signs.Ranks.rank_zero _ fun _ _ h => preserves p hits supp h

end Dissertation.Phase2.Paths
