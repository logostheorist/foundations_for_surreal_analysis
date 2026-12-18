import SurrealAnalysis.Pairs.P2Measures

/-! Explicit long words in phithm and the concluding length comparison. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B060 (length length_ordinal le_length)
open Ordinal _root_.Order

/-- An initial string of k pluses and then a minus at k + 2i for
each i below the specified limit. The finite leading pair is absorbed. -/
theorem displayed_counts (ξ : Ordinal.{u}) :
    let μ := omega0 ^ (ξ + 1)
    let κ := omega0 ^ (ξ + 1 + 1)
    ∃ a b c : Scale.{u}, Long a 3 κ ∧ Long b 2 κ ∧ Long c 1 μ ∧
      phi (a.val+c.val) = κ+μ ∧ phi b.val = κ ∧
      phi (a.val+c.val+b.val) = κ+κ+μ := by
  have h : IsLimit (omega0 ^ (ξ + 1)) :=
    isLimit_opow_left isLimit_omega0 (Ordinal.succ_pos ξ).ne'
  have g : IsLimit (omega0 ^ (ξ + 1 + 1)) :=
    isLimit_opow_left isLimit_omega0 (Ordinal.succ_pos (ξ+1)).ne'
  obtain ⟨a,ha⟩ := long_exists (succ (succ (1 : Ordinal.{u}))) g
  obtain ⟨b,hb⟩ := long_exists (succ (1 : Ordinal.{u})) g
  obtain ⟨c,hc⟩ := long_exists 1 h
  obtain ⟨p,q,r⟩ := ha.single
  obtain ⟨s,t,w⟩ := hb.extend p q
  have k : succ (1:Ordinal.{u}) = 2 := by rw [← Ordinal.add_one_eq_succ,one_add_one_eq_two]
  have j : succ (succ (1:Ordinal.{u})) = 3 := by rw [k,← Ordinal.add_one_eq_succ]; norm_num
  exact ⟨a,b,c,j ▸ ha,k ▸ hb,hc,
    by rw [(hc.extend (p.mono (le_succ _)) q).2.2,r],hb.single.2.2,
    by rw [add_right_comm,(hc.extend s t).2.2,w,r]⟩

theorem ordinal_plus (a : Ordinal.{u}) : constant (toSurreal a) 2 := by
  intro i l
  rw [length_ordinal] at l
  obtain ⟨y,hy,h⟩ := realise_prefix (word (toSurreal a)) i
    (show i ≤ length (toSurreal a) from (length_ordinal _).symm ▸ l.le)
  have v : y < toSurreal a := (le_length _).trans_lt (toSurreal.strictMono (hy.trans_lt l))
  have u := at_index (i := i) (ordered v) h
  rw [← hy,stop] at u
  rw [hy] at u
  exact (Word.colors _ _ (show i < length (toSurreal a) by simpa only [length_ordinal])).resolve_left
    (fun r => by rw [r] at u; omega)

theorem single_pair_long (a : Ordinal.{u}) :
    ∃ x : Surreal.{u}, phi x = 1 ∧ a < length x := by
  have p : 0 < toSurreal (succ a) := B049.emb_zero.symm.trans_lt
    (toSurreal.strictMono (Ordinal.succ_pos _))
  exact ⟨_,B046.phi_constant p (ordinal_plus _),by rw [length_ordinal];exact lt_succ _⟩

end Dissertation.Phase2.Measures
