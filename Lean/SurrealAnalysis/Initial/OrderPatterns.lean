import SurrealAnalysis.Initial.P2B107Coverage

/-! B166. One-variable extension of a finite order pattern. The entries
already placed may coincide. The target may be any linear order. -/
namespace Dissertation.InitialOrders
variable {A B I : Type*} [LinearOrder A] [LinearOrder B] [Fintype I]
  [DenselyOrdered A] [Nonempty A] [NoMinOrder A] [NoMaxOrder A]

theorem extend_pattern (a : I → A) (b : I → B)
    (same : ∀ i j, a i < a j ↔ b i < b j) (y : B) :
    ∃ x : A, ∀ i, (a i < x ↔ b i < y) ∧ (x < a i ↔ y < b i) := by
  by_cases tied : ∃ j, y = b j
  · obtain ⟨j,rfl⟩ := tied
    exact ⟨a j,fun i => ⟨same i j,same j i⟩⟩
  let l := (Finset.univ.filter (fun i => b i < y)).image a
  let r := (Finset.univ.filter (fun i => y < b i)).image a
  have sep : ∀ x ∈ l, ∀ z ∈ r, x < z := by
    intro x hx z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact (same i j).mpr ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2)
  obtain ⟨x,lo,hi⟩ := ClusterH.finite_cut l r sep
  refine ⟨x,fun i => ?_⟩
  rcases lt_or_gt_of_ne (show y ≠ b i from fun e => tied ⟨i,e⟩) with lt | gt
  · have h := hi (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,lt⟩,rfl⟩)
    exact ⟨iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge lt.le),iff_of_true h lt⟩
  · have h := lo (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,gt⟩,rfl⟩)
    exact ⟨iff_of_true h gt,iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge gt.le)⟩

#print axioms extend_pattern
end Dissertation.InitialOrders
