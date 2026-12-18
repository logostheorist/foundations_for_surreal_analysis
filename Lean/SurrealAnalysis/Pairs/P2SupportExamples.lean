import SurrealAnalysis.Pairs.P2Sumsets
import SurrealAnalysis.Pairs.Counterexamples
import SurrealAnalysis.Uniformity.ConsequencesOfCuts

/-! The two particular series in the remark after nuthm. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B047 Dissertation.Phase2.Cuesta
open Scale (active coeff)
open Ordinal _root_.Order
open scoped NaturalOps Classical

def descending (a : Surreal.{u}) (n : ℕ) := exponent.symm (-(a+n))

theorem desc (a : Surreal.{u}) : Desc (descending a) := by
  intro i j h
  exact decreasing.mpr (neg_lt_neg (add_lt_add_left (by exact_mod_cast h : (i:Surreal.{u}) < j) a))

theorem series_coeff {a x : Surreal.{u}} (h : Tail x (descending a)) (e : Surreal.{u}) :
    c x e = if ∃ n : ℕ, -(a+n) = e then 1 else 0 := by
  rw [c,h]; simp only [descending,Equiv.apply_eq_iff_eq]

theorem unit_length : nu (1:Surreal.{u}) = 1 := by
  rw [← unit_val]
  have m : ∀ d, d ∈ active unitScale.{u}.val ↔ unitScale = d := by
    intro d
    rw [← Scale.nonzero_iff,single]
    simp
  have h := (supportScan _).inside _ ((m _).mpr rfl)
  apply le_antisymm
  · by_contra! l
    obtain ⟨a,ha,ea⟩ := (supportScan unitScale.{u}.val).full _ l
    obtain ⟨b,hb,eb⟩ := (supportScan unitScale.{u}.val).full _ (zero_lt_one.trans l)
    rw [← (m _).mp ha] at ea
    rw [← (m _).mp hb] at eb
    exact zero_ne_one (eb.symm.trans ea)
  · exact one_le_iff_ne_zero.mpr (fun e => ((Ordinal.zero_le _).trans_lt h).ne e.symm)

theorem omega_twice : omega0 ♯ omega0 = (omega0 : Ordinal.{u}) + omega0 := by
  apply le_antisymm _ (add_le_nadd _ _)
  simpa [block,Ordinal.div_self omega0_ne_zero,one_nadd,← Ordinal.add_one_eq_succ,
    mul_add] using (Dissertation.B045.block_bound omega0_ne_zero
      (show Principal (· ♯ ·) (omega0:Ordinal.{u}) by simpa using
        (principal_natural (1:Ordinal.{u}))) omega0 omega0)

theorem examples_exact :
    ∃ x y : Surreal.{u},
      (∀ e, c x e = if ∃ n : ℕ, -(1+(n:Surreal.{u})) = e then 1 else 0) ∧
      (∀ e, c y e = if ∃ n : ℕ, -(toSurreal omega0 + (n:Surreal.{u})) = e then 1 else 0) ∧
      Disjoint (S 1) (S x) ∧ nu x = omega0 ∧ nu (1+x) = omega0 ∧
      nu (1+x) < nu 1 ♯ nu x ∧ (0 : Surreal.{u}) ∈ S (1+x) ∩ S (1+y) ∧
      nu (1+y) = omega0 ∧ nu (1+x+(1+y)) = omega0 * 2 ∧
      nu (1+x+(1+y)) = nu (1+x) ♯ nu (1+y) := by
  let s := descending (1 : Surreal.{u})
  let t := descending (toSurreal omega0 : Surreal.{u})
  let e := unitScale.{u}
  have ev : exponent e = 0 := (onto (0 : Surreal.{u})).choose_spec
  have h : Desc s := desc _
  have g : Desc t := desc _
  have l : (s 0).val < e.val := by rw [← increasing,ev]; simp [s,descending]
  have v (n : ℕ) : (t 0).val < (s n).val := by
    rw [← increasing]
    simp only [t,s,descending,Equiv.apply_symm_apply,Nat.cast_zero,add_zero,neg_lt_neg_iff]
    simpa [Nat.cast_succ,add_comm] using (Dissertation.CutReview.finite_lt.{u} (n+1))
  obtain ⟨x,hx⟩ := tail_exists h
  obtain ⟨y,hy⟩ := tail_exists g
  have a := omega_support (prepend_desc h l) (head_tail hx e)
  have b := omega_support (prepend_desc g ((v 0).trans l)) (head_tail hy e)
  have r : nu x = omega0 := omega_support h (fun f => by
    rw [← Scale.nonzero_iff,hx];simp)
  have d : Disjoint (S e.val) (S x) := by
    apply Set.disjoint_left.mpr
    intro i hi mi
    rw [in_support,c,single] at hi
    rw [in_support,c,hx] at mi
    split at hi
    next eq =>
      split at mi
      next m =>
        obtain ⟨n,q⟩ := m
        exact ((h.antitone (Nat.zero_le n)).trans_lt l).ne
          (congrArg Scale.val (q.trans eq.symm))
      exact mi rfl
    exact hi rfl
  have meet : (0 : Surreal.{u}) ∈ S (e.val+x) ∩ S (e.val+y) := by
    rw [← ev,Set.mem_inter_iff,mem_S,mem_S]
    exact ⟨(head_tail hx e _).mpr ⟨0,rfl⟩,(head_tail hy e _).mpr ⟨0,rfl⟩⟩
  let z := e.val+x+(e.val+y)
  have incl (d : Scale.{u}) (m : (∃ n, s n = d) ∨ (∃ n, t n = d)) :
      d ∈ active z := by
    rw [← Scale.nonzero_iff]
    simp only [z,Scale.coeff_add,Pi.add_apply,single,hx d,hy d]
    split_ifs <;> norm_num
    all_goals tauto
  have total : nu z = omega0+omega0 := by
    apply le_antisymm
    · exact (nu_add _ _).trans_eq (by rw [a,b,omega_twice])
    apply ranks (x := z) g (fun n => incl _ (.inr ⟨n,rfl⟩))
    have aux (n : ℕ) : (n:Ordinal.{u}) ≤ (supportScan z).before (s n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
        exact succ_le_of_lt (ih.trans_lt ((supportScan z).step _ _
          (incl _ (.inl ⟨n,rfl⟩)) (h (Nat.lt_succ_self n))))
    by_contra! lt
    obtain ⟨n,hn⟩ := lt_omega0.mp lt
    exact (aux n).not_lt (((supportScan z).step _ _ (incl _ (.inl ⟨n,rfl⟩)) (v n)).trans_eq hn)
  have one : e.val = 1 := unit_val
  unfold z at total
  rw [one] at a b d meet total
  exact ⟨x,y,series_coeff hx,series_coeff hy,d,r,a,
    by rw [a,unit_length,r,one_nadd]; exact lt_succ _,meet,b,
    by rw [total,show (2:Ordinal.{u}) = 1+1 from one_add_one_eq_two.symm,mul_add,mul_one],by rw [total,a,b,omega_twice]⟩

end Dissertation.Phase2.Measures
