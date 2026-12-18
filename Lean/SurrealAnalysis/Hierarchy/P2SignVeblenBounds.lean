import SurrealAnalysis.Hierarchy.P2SignWordCuts

/-! Birthday and ordinal agreement by two inductions on the canonical
word construction. The field closure used here is proved on the quotient. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

variable {F : Maps.{u}} {a : Ordinal.{u}}

theorem Canonical.bound (k : Canonical F) (a : Ordinal.{u}) : BirthdayBound a (F a) := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with e|h
    · subst a
      rw [k.base]
      intro x
      rw [phi_zero]
      exact omega_upper x
    have stage (d : Ordinal.{u}) : ∀ x, length x = d → length (F a x) ≤ phi a d := by
      induction d using Ordinal.induction with
      | h d prior =>
        intro x hx
        have fixed : omega0 ^ phi a d = phi a d := by
          simpa only [phi_zero] using phi_fixed h d
        have words := word_closed (G := earlier F a) (T := phi a d) (by
          intro i z hz
          exact (ih _ (atIndex i).property z).trans_lt
            (((phi_normal _).strictMono hz).trans_eq (phi_fixed (atIndex i).property d)))
        have options (y : Surreal.{u}) (hy : Prior y x) : length (F a y) < phi a d := by
          have u := (prior_shorter hy).trans_eq hx
          exact (prior _ u y rfl).trans_lt ((phi_normal a).strictMono u)
        refine Ranks.evaluated_cut (k.rule a h x) ?_
        rintro _ (⟨w,z,l,rfl⟩|⟨w,z,⟨y,r,rfl⟩,rfl⟩)
        · apply words
          rcases l with rfl|⟨y,l,rfl⟩
          · rw [length_zero]
            exact phi_pos h d
          exact (scaled_closed fixed (options y l.1)).1
        exact words w _ (scaled_closed fixed (options y r.1)).2
    exact fun x => stage _ x rfl

theorem empty_right {A : Sides.{u}} {x : Surreal.{u}} (p : Presents A x) (r : A.R = ∅) :
    x = toSurreal (length x) := by
  apply unique_value p
  refine ⟨⟨fun z hz => (p.1.1 _ hz).trans_le (le_length x),by simp [r]⟩,?_⟩
  rw [length_ordinal]
  exact p.2

theorem Canonical.ordinal (k : Canonical F) (h : 0 < a) (d : Ordinal.{u}) :
    F a (toSurreal d) = toSurreal (length (F a (toSurreal d))) := by
  apply empty_right (k.rule a h _)
  ext z
  refine ⟨?_,fun q => False.elim q⟩
  rintro ⟨w,y,⟨x,hx,rfl⟩,rfl⟩
  have l := prior_shorter hx.1
  rw [length_ordinal] at l
  exact False.elim ((lt_ordinal_of_length_lt l).asymm hx.2)

theorem Canonical.agrees (k : Canonical F) (a : Ordinal.{u}) : Agrees a (F a) := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with e|h
    · subst a
      rw [k.base]
      intro d
      rw [phi_zero]
      exact Dissertation.Passing.omega_ordinal _
    intro d
    induction d using Ordinal.induction with
    | h d smaller =>
      let x := F a (toSurreal d)
      have ord : x = toSurreal (length x) := k.ordinal h d
      have low : phi a d ≤ length x := by
        rw [phi_eq_enumeration h.ne']
        apply enumOrd_le_of_forall_lt
        · apply Set.mem_iInter.mpr
          intro b
          apply Set.mem_iInter.mpr
          intro t
          change phi b (length x) = length x
          apply toSurreal.injective
          rw [← ih b t,← ord]
          exact k.fixed _ _ t _
        · intro e l
          rw [← phi_eq_enumeration h.ne']
          apply toSurreal.lt_iff_lt.mp
          rw [← ord,← smaller e l]
          exact k.strict a (toSurreal.strictMono l)
      have hi : length x ≤ phi a d := by
        simpa only [length_ordinal] using k.bound a (toSurreal d)
      exact ord.trans (congrArg toSurreal (hi.antisymm low))

theorem Canonical.ranks (k : Canonical F) (a : Ordinal.{u}) :
    (VR (F a) = ↑a ∧ PVR (F a) 0 = ↑a ∧ ∀ d, PVR (F a) d ≤ ↑a) ∧
    (BVR (F a) = ↑a ∧ PBVR (F a) 0 = ↑a ∧ ∀ d, PBVR (F a) d ≤ ↑a) :=
  Ranks.calibration a (k.bound a) (k.agrees a)

theorem Canonical.table (k : Canonical F) (a d : Ordinal.{u}) :
    ∀ b ≤ a, Preserves (F b) (phi (a+1) d) := by
  intro b h x hx
  exact (k.bound b x).trans_lt (((phi_normal b).strictMono hx).trans_eq
    (phi_fixed (lt_succ_iff.mpr h) d))

end Dissertation.Phase2.Signs.Veblen
