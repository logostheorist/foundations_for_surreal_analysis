import SurrealAnalysis.Translation.P2Translation
import SurrealAnalysis.Surds.P2OmegaHalf
import SurrealAnalysis.NormalForms.P2CuestaDecomposition

/-! Addendum 3. Tests of the extra coefficient conditions in the mixed
sign cases, using the actual ordinal heads. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal)
open Dissertation.ChainReview
local notation "ι" => Ordinal.toSurreal
variable {x y z : Surreal.{u}} {p q r : Pair.{u}}
open B045 B047 Majorants Cuesta _root_.Order
open scoped Cuesta

theorem little_head (p : 0 < x) (l : x+x ≤ 1) : nHead x = 0 := by
  have ht : Tr x (head x) := (greatest x).choose_spec.1
  obtain ⟨B,t⟩ := ht
  have eq : H x = 0 := by
    rcases (Ordinal.zero_le (head x)).eq_or_lt with g|g
    · rw [H,← g,emb_zero]
    have low : 1 ≤ B.trunc x := by
      rw [t,← emb_unit]
      exact toSurreal.monotone (one_le_iff_pos.mpr g)
    have m := B.close x
    have b : B.mem x := B.smaller (by
      rw [abs_of_pos p,abs_of_nonneg (sub_nonneg.mpr (by linarith))]
      linarith) m
    rw [H,← t,B.trunc_zero b]
  rw [nHead,nu_zero_iff,eq]

theorem in_unit (a : Ordinal.{u}) (p : ι a < x) (l : x < y) (q : y < ι a + 1) :
    Passing.Red x y := by
  have u : alpha x = succ a := by
    rw [cell,emb_succ,below_succ]
    exact ⟨(l.trans q).le,p⟩
  rw [Passing.cell_test,u,emb_succ]
  exact ⟨l,q⟩

/-- At a translation strictly between −b and zero, failure can occur
with the ordinal head of |c| empty. The universal test on its empty
index set is then true for every proposed coefficient condition. -/
theorem empty_head_test :
    let a : Surreal.{u} := 7/4
    let b : Surreal.{u} := 3/2
    let c : Surreal.{u} := -(1/2)
    0 < b ∧ b < a ∧ -b < c ∧ c < 0 ∧ Passing.Red b a ∧
    ¬Passing.Red (b+c) (a+c) ∧
    ∀ P : Ordinal.{u} → Prop, ¬ (nHead |c| ≠ 0 ↔ ∀ i < nHead |c|, P i) := by
  intro a b c
  have h : nHead |c| = 0 := by
    unfold c
    rw [abs_neg,abs_of_pos (by norm_num : (0:Surreal.{u}) < 1/2)]
    exact little_head (by norm_num) (by norm_num)
  have l : b < a := by unfold a b; norm_num
  refine ⟨by unfold b;norm_num,l,by unfold b c;norm_num,by unfold c;norm_num,
    in_unit 1 ?_ l ?_,(failure l c).mpr ⟨1,?_⟩,?_⟩
  · rw [emb_unit];unfold b;norm_num
  · rw [emb_unit];unfold a;norm_num
  · rw [emb_unit];unfold a b c;norm_num
  exact fun _ e => e.mpr (fun i t => (t.not_le (h.le.trans (Ordinal.zero_le i))).elim) h

theorem large_head {c : Surreal.{u}} (h : c = ι omega0 + 1/2) :
    0 < nHead c := by
  obtain ⟨d,v⟩ := onto (1:Surreal.{u})
  have eq : d.val = ι omega0 := by rw [← scale_value,v,Measures.omega_one]
  have s : unitScale.weak.trunc d.val = d.val := by
    apply pure_iff_trunc.mp
    apply pure_iff.mpr
    intro e he
    have z := e.nonzero_iff.mpr he
    rw [coeff_of_scale] at z
    split at z
    next a =>
      rw [← a,eq]
      show (1:Surreal.{u}) < ι omega0
      rw [← emb_unit];exact toSurreal.strictMono one_lt_omega0
    exact (z rfl).elim
  have k : omega0 ≤ head c := by
    apply le_head
    refine ⟨unitScale.weak,?_⟩
    rw [h,← eq,Ball.trunc_add,s,← real_half,real_weak,add_zero]
  apply Ordinal.pos_iff_ne_zero.mpr
  rw [nHead,Ne,nu_zero_iff,H,← emb_zero]
  exact fun t => (omega0_pos.trans_le k).ne' (toSurreal.injective t)

/-- The existential index demanded in the ordinal head of |a|
cannot exist, yet the two translated numbers share a minus. -/
theorem missing_index :
    let a : Surreal.{u} := -(1/8)
    let b : Surreal.{u} := -(1/4)
    let c : Surreal.{u} := ι omega0 + 1/2
    b < a ∧ a < 0 ∧ 0 < c ∧ -b < c ∧ Passing.Red (b+c) (a+c) ∧
    ¬ (∀ i < nHead c, ∃ j, j < nHead |a|) := by
  intro a b c
  have t := nonneg (omega0:Ordinal.{u})
  have k : nHead |a| = 0 := by
    unfold a
    rw [abs_neg,abs_of_pos (by norm_num : (0:Surreal.{u}) < 1/8)]
    exact little_head (by norm_num) (by norm_num)
  have l : b < a := by unfold b a;norm_num
  refine ⟨l,by unfold a;norm_num,by unfold c;linarith,by unfold b c;linarith,
    in_unit omega0 ?_ (add_lt_add_right l c) ?_,?_⟩
  · unfold b c;linarith
  · unfold a c;linarith
  intro f
  obtain ⟨j,hj⟩ := f 0 (large_head rfl)
  exact hj.not_le (k.le.trans (Ordinal.zero_le j))

theorem lower_ordinal {s r : ℝ} {a : Ordinal.{u}} : ¬Red (ι a,s) (x,r) := by
  rintro ⟨l,f|f⟩
  · exact (shared_cell l).mp f ⟨a,le_rfl,l.le⟩
  have k := follows_same (show ι a < x from l) f.1
  rw [fixed] at k
  exact l.not_le ((major x).trans_eq (congrArg ι k.symm))

theorem no_full_test (s r : ℝ) :
    let a : Surreal.{u} := 7/4
    let b : Surreal.{u} := 3/2
    let c : Surreal.{u} := -(1/2)
    ¬Red (b+c,s) (a+c,r) := by
  intro a b c
  rw [show b+c = ι 1 by rw [emb_unit];unfold b c;norm_num]
  exact lower_ordinal

theorem exhausted_index :
    let a : Surreal.{u} := ι (2 : Ordinal.{u})
    let b : Surreal.{u} := 3/2
    let c : Surreal.{u} := -(1/2)
    0 < b ∧ b < a ∧ -b < c ∧ c < 0 ∧ Follows b a ∧ Red (b,1) (a,1/3) ∧
      ¬Passing.Red (b+c) (a+c) ∧ ¬nHead a < nu a := by
  intro a b c
  have ea : a = 2 := by
    change ι (2:Ordinal.{u}) = _
    simpa using Passing.cast.{u} 2
  have hb : alpha b = 2 := by
    rw [show (2:Ordinal.{u}) = succ 1 by rw [← Ordinal.add_one_eq_succ];norm_num]
    rw [cell,emb_succ,below_succ,emb_unit]
    unfold b
    norm_num
  have l : b < a := by rw [ea];unfold b;norm_num
  have f : Follows b a := follows_ordinal l hb
  refine ⟨by unfold b;norm_num,l,by unfold b c;norm_num,by unfold c;norm_num,
    f,⟨l,.inr ⟨f,third⟩⟩,(failure l c).mpr ⟨1,?_⟩,?_⟩
  · rw [emb_unit,ea];unfold b c;norm_num
  unfold a
  rw [nHead,H,head_ord]
  exact lt_irrefl _

end Dissertation.Phase2.Reduction
