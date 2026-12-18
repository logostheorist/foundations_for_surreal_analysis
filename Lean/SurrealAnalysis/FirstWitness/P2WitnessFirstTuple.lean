import SurrealAnalysis.Witnesses.WitnessHeights

/-! Foreword. Keep the witness predicate in the ambient structure.
The cutoff includes the parameters, even when no single witness is distinguished. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness
open Dissertation.Witness Ordinal Order

variable {B : Type v} (b : B → Ordinal.{u}) {n : ℕ} (a : Fin n → B)
  (P : B → Prop) (h : ∃ y, P y)

theorem first_tuple_iff (t : Ordinal.{u}) :
    succ (max (tuple b a) (height b P h)) ≤ t ↔
      (∀ i, b (a i) < t) ∧ ∃ y, P y ∧ b y < t := by
  rw [succ_le_iff,max_lt_iff,below]
  refine ⟨fun p => ⟨fun i => (Ordinal.le_iSup (fun j => b (a j)) i).trans_lt p.1,p.2⟩,?_⟩
  rintro ⟨ha,y,hy,ht⟩
  refine ⟨?_,y,hy,ht⟩
  cases isEmpty_or_nonempty (Fin n) with
  | inl e =>
    rw [tuple,ciSup_of_empty]
    exact (Ordinal.zero_le _).trans_lt ht
  | inr e =>
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => b (a j))
      Finset.univ_nonempty
    exact (Ordinal.iSup_le fun j => hi j (Finset.mem_univ _)).trans_lt (ha i)

theorem first_tuple :
    IsLeast {t : Ordinal.{u} | 0 < t ∧ (∀ i, b (a i) < t) ∧ ∃ y, P y ∧ b y < t}
      (succ (max (tuple b a) (height b P h))) :=
  ⟨⟨succ_pos _,(first_tuple_iff b a P h _).mp le_rfl⟩,
    fun t ht => (first_tuple_iff b a P h t).mpr ht.2⟩

theorem first_empty :
    IsLeast {t : Ordinal.{u} | 0 < t ∧ ∃ y, P y ∧ b y < t} (succ (height b P h)) := by
  simpa [tuple,ciSup_of_empty] using first_tuple b (Fin.elim0 : Fin 0 → B) P h

end Dissertation.Phase2.Witness
