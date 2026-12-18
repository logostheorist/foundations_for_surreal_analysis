import SurrealAnalysis.Reduction.Chains

/-! B087. Concrete failures of the converse and inclusion maximality. -/
noncomputable section
universe u
namespace Dissertation.ChainReview
open Ordinal Dissertation.B049 Dissertation.SurdReview
local notation "ι" => Ordinal.toSurreal

def half := Surreal.powHalf.{u} 1
def threeQuarters := half.{u} + Surreal.powHalf 2

theorem fractions :
    2 * half.{u} = 1 ∧ 4 * threeQuarters.{u} = 3 ∧
    0 < half.{u} ∧ half.{u} < threeQuarters.{u} ∧ threeQuarters.{u} < 1 := by
  have h := Surreal.double_powHalf_succ_eq_powHalf.{u} 0
  rw [Surreal.powHalf_zero] at h
  have q := Surreal.double_powHalf_succ_eq_powHalf.{u} 1
  change 2 * Surreal.powHalf.{u} 1 = 1 at h
  change 2 * Surreal.powHalf.{u} 2 = Surreal.powHalf 1 at q
  unfold threeQuarters half
  exact ⟨h,by linarith,by linarith,by linarith,by linarith⟩

theorem unit_interval {x : Surreal.{u}} (p : 0 < x) (q : x < 1) :
    alpha x = 1 ∧ Allowed (x,1) := by
  have a : 0 < alpha x := toSurreal.lt_iff_lt.mp (by rw [emb_zero]; exact p.trans_le (major x))
  have l : alpha x = 1 := by
    refine (least (by rw [emb_unit]; exact q.le)).antisymm ?_
    simpa only [Order.succ_eq_add_one,zero_add] using (Order.succ_le_iff.mpr a)
  refine ⟨l,one_ne_zero,?_⟩
  intro b (e : x = ι b)
  rw [e,fixed] at l
  rw [e,l,emb_unit] at q
  exact q.false.elim

theorem empty_bound : LeastBound (∅ : Set Pair.{u}) 0 :=
  ⟨fun _ h => h.elim,fun b _ => Ordinal.zero_le b⟩

theorem counterexample :
    let x : Pair.{u} := (half,1)
    let y : Pair.{u} := (threeQuarters,1)
    let z : Pair.{u} := (1,1/3)
    let C := ({x} : Set Pair.{u})
    let D := insert z C
    Chain C ∧ Greatest C x ∧ LeastBound C 1 ∧ (∀ p ∈ C, p.1 ≠ ι (1 : Ordinal.{u})) ∧
      Above C z ∧ Chain D ∧ Greatest D z ∧ (¬ ∃ q, Above D q) ∧
      Red x y ∧ Red y z ∧ D ⊂ insert y D ∧ Chain (insert y D) := by
  intro x y z C D
  obtain ⟨_,_,p,xy,yz⟩ := fractions.{u}
  obtain ⟨ax,okx⟩ := unit_interval p (xy.trans yz)
  obtain ⟨ay,oky⟩ := unit_interval (p.trans xy) yz
  have c : Chain C := by
    constructor
    · intro t ht
      rw [Set.mem_singleton_iff.mp ht]
      exact okx
    · intro s hs t ht
      exact Or.inl ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm)
  have b : LeastBound C 1 := (bound_iff c (p := x) rfl).mpr ax.symm
  have miss : ∀ t ∈ C, t.1 ≠ ι (1 : Ordinal.{u}) := by
    intro t ht
    rw [Set.mem_singleton_iff.mp ht,emb_unit]
    exact (xy.trans yz).ne
  have top := extend c b miss third
  rw [emb_unit] at top
  obtain ⟨above,d,g,stop⟩ := top
  have r : Red x y := (reduction_iff oky).mpr ⟨xy,ax.trans ay.symm⟩
  have s : Red y z := (reduction_iff above.1).mpr ⟨yz,by
    change alpha threeQuarters.{u} = alpha (1 : Surreal.{u})
    rw [ay,← emb_unit,fixed]⟩
  refine ⟨c,⟨rfl,fun _ h => Or.inl (Set.mem_singleton_iff.mp h)⟩,b,miss,above,d,g,stop,r,s,
    Set.ssubset_insert ?_,insert_chain d oky ?_⟩
  · intro hy
    rcases Set.mem_insert_iff.mp hy with e | e
    · exact s.1.ne (congrArg Prod.fst e)
    · exact r.1.ne (congrArg Prod.fst (Set.mem_singleton_iff.mp e).symm)
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with e | e
    · rw [e]
      exact Or.inr s
    · rw [Set.mem_singleton_iff.mp e]
      exact Or.inl r

/-- Linked observation for Passing Theorem 4. This tests only the displayed
pointwise requirement. A recursive rule for the entries would be extra data. -/
def FirstSequence (n : ℕ) : Prop :=
  ∃ f : Fin n → Surreal.{u} × Surreal.{u},
    ∀ i, (f i).1 < (f i).2 ∧ SharedMinus (f i).1 (f i).2

theorem no_longest :
    ¬ ∃ n : ℕ, FirstSequence.{u} n ∧ ∀ m, FirstSequence.{u} m → m ≤ n := by
  rintro ⟨n,_,upper⟩
  obtain ⟨_,_,p,xy,yz⟩ := fractions.{u}
  have e := (unit_interval p (xy.trans yz)).1
  apply (Nat.lt_succ_self n).not_le
  apply upper
  refine ⟨fun _ => (half,threeQuarters),fun _ => ⟨xy,(shared_cell xy).mpr ?_⟩⟩
  rintro ⟨a,low,high⟩
  have l := least low
  rw [e] at l
  have t := (toSurreal.monotone l).trans high
  rw [emb_unit] at t
  exact yz.not_le t

end Dissertation.ChainReview
