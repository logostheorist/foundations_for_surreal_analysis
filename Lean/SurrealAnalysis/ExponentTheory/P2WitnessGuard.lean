import SurrealAnalysis.ExponentTheory.P2WitnessInfinitesimal

/-! The first fixed interval, applied to the actual positive-domain g.
The only exponential input to (15) is now the monomial relation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language
open Dissertation.B060 Dissertation.SurdReview Dissertation.LeaderGraph
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Growth
local notation "ι" => Ordinal.toSurreal

theorem fixed_small (a : Surreal.{u}) (upper : a < 1) (above : ∀ n, tiny n < a) :
    g a = a := by
  induction a using (InvImage.wf length wellFounded_lt).induction with
  | h a ih =>
    have pos := tiny_zero.ge.trans_lt (above 0)
    have hi := (g_strict pos upper).trans_eq g_one
    obtain ⟨c,e,w⟩ := g_canonical a pos
    have lo (n : ℕ) : tiny n < g a :=
      (tiny_value n).symm.trans_lt (g_strict (tiny_positive _) (above _))
    have between : Between (canonical a) (g a) := by
      constructor
      · intro y hy
        by_cases k : ∀ n, tiny n < y
        · rw [← ih y (prior_shorter hy.1) (hy.2.trans upper) k]
          exact g_strict (tiny_zero.ge.trans_lt (k 0)) hy.2
        push_neg at k
        obtain ⟨n,l⟩ := k
        exact l.trans_lt (lo n)
      intro y hy
      rcases lt_or_ge y 1 with l|l
      · rw [← ih y (prior_shorter hy.1) l (fun n => (above n).trans hy.2)]
        exact g_strict pos hy.2
      exact hi.trans_le l
    apply unique_value (A := canonical a) _ (canonical_presents a)
    refine ⟨between,fun t p => (w.2 a ?_).trans ((canonical_presents a).2 t p)⟩
    constructor
    · rintro b (b0|⟨y,hy,py,rfl⟩)
      · rw [Set.mem_singleton_iff.mp b0,← (ind_eq_iff pos.ne').mpr e]
        apply lt_of_le_of_lt _ pos
        apply (ind_le_iff pos.ne').mpr
        exact ⟨1,by rw [Dissertation.ExpDiagram.unit,abs_one,Nat.cast_one,
          one_mul,abs_of_pos pos]; exact upper.le⟩
      by_cases k : ∀ n, tiny n < y
      · rw [ih y (prior_shorter hy.1) (hy.2.trans upper) k]
        exact hy.2
      push_neg at k
      obtain ⟨n,l⟩ := k
      exact ((g_mono py (l.trans (tiny_mono (Nat.lt_succ_self n)).le)).trans_eq
        (tiny_value n)).trans_lt (above _)
    rintro _ ⟨y,hy,rfl⟩
    rcases lt_or_ge y 1 with l|l
    · rw [ih y (prior_shorter hy.1) l (fun n => (above n).trans hy.2)]
      exact hy.2
    exact upper.trans_le (g_one.ge.trans (g_mono zero_lt_one l))

variable {E : Surreal.{u} → Surreal.{u}}
theorem guarded (rel : Dissertation.ExpDiagram.Relation E g) (B : Initial.{u} → Initial.{u}) :
    letI := fullOps E
    Surreal.{u} ⊨ sentence (block (table := baseTable B) (caps := caps.{u}) .guarded) := by
  apply guard_sentence _ rel
  intro a p k h
  exact fixed_small a k (fun n => by
    cases n with
    | zero => rw [tiny_zero]; exact p
    | succ n => exact h _ (Nat.succ_pos _))

theorem capped (m : StrictMono E) (rel : Dissertation.ExpDiagram.Relation E g)
    {t : T Empty} (h : t ∈ caps.{u}) (B : Initial.{u} → Initial.{u}) :
    letI := fullOps E
    Surreal.{u} ⊨ sentence (block (table := baseTable B) (.capped t h)) :=
  capped_sentence m rel g_ordinal g_canonical h B

theorem initial_values (h : ∀ a : Initial.{u}, length (E a.val) < eps 0)
    (rel : Dissertation.ExpDiagram.Relation E g) :
    sentence (ground (Fix one)) ∈ proposed (restrictExp h) ∧
    sentence (ground inverseAt) ∈ proposed (restrictExp h) ∧
    ∀ (a : Ordinal.{u}) (l : a < eps 0), 0 < a →
      sentence (ground (Fix (numeral a l))) ∈ proposed (restrictExp h) :=
  recorded_values h g_ordinal g_canonical rel

theorem above_caps :
    let b := ι (eps (0 : Ordinal.{u})) - 1
    1 < b ∧ (∀ a, a < eps 0 → ι a < b) ∧ b < g b := by
  let E : Surreal.{u} → Surreal.{u} := fun x => omegaMap (omegaMap (g (ind x)))
  have rel : Dissertation.ExpDiagram.Relation E g := by
    intro x _
    unfold E
    rw [ind_omega]
  obtain ⟨a,b,c,_⟩ := obstruction g_canonical rel
  exact ⟨a,b,c⟩

end Dissertation.Phase2.Witness.Omega
