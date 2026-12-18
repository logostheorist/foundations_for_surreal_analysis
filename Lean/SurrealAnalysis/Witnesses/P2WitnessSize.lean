import SurrealAnalysis.Witnesses.P2WitnessCounting

/-! Derive local boundedness by actually enumerating the two sorts of
questions and estimating their common supremum by cofinality. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Count
open FirstOrder FirstOrder.Language Cardinal Dissertation.Witness
open scoped Classical
variable {L : Language.{u,u}} {X : Type u} {B : Type*} [L.Structure B]
  {b : B → Ordinal.{u}} {U t : Ordinal.{u}}

def cost (b : B → Ordinal.{u}) (read : X → B) : Questions L X → Ordinal.{u}
  | .inl ⟨q,x⟩ => if h : ∃ y, Sat q (read ∘ x) y then
      Order.succ (least b q (read ∘ x) h) else 0
  | .inr ⟨⟨_,g⟩,x⟩ => Order.succ (b (Structure.funMap g (read ∘ x)))

theorem cost_lt (c : Ceiling b U) (l : Ordinal.IsLimit U) (read : X → B)
    (i : Questions L X) : cost b read i < U := by
  rcases i with ⟨q,x⟩ | ⟨⟨n,g⟩,x⟩
  · rw [cost]
    split
    next h => exact l.succ_lt (c.least_lt h)
    exact c.1
  exact l.succ_lt (c.2 _)

theorem below_cost (c : Ceiling b U) (read : X → B)
    (covers : ∀ y, b y < t → ∃ z, read z = y) :
    enlarged L b t ≤ iSup (cost (L := L) b read) := by
  have all {n : ℕ} (x : Fin n → B) (h : tuple b x < t) : ∃ v, read ∘ v = x := by
    have a (i : Fin n) := covers (x i)
      ((Ordinal.le_iSup (fun j => b (x j)) i).trans_lt h)
    exact ⟨fun i => (a i).choose,funext (fun i => (a i).choose_spec)⟩
  refine (enlarged_iff c).mpr ⟨(profile_iff c).mpr ?_,?_⟩
  · intro q _ x h p
    obtain ⟨v,rfl⟩ := all x h
    have j := Ordinal.le_iSup (cost (L := L) b read) (.inl ⟨q,v⟩)
    rw [cost,dif_pos p] at j
    exact Order.succ_le_iff.mp j
  · intro n g x h
    obtain ⟨v,rfl⟩ := all x h
    exact Order.succ_le_iff.mp (Ordinal.le_iSup (cost (L := L) b read)
      (.inr ⟨⟨n,g⟩,v⟩))

theorem local_bound (c : Ceiling b U) (read : X → B)
    (covers : ∀ y, b y < t → ∃ z, read z = y)
    (size : max ℵ₀ (max L.card #X) < U.cof) : enlarged L b t < U := by
  have l := Ordinal.aleph0_le_cof.mp ((le_max_left _ _).trans size.le)
  exact (below_cost c read covers).trans_lt
    (Ordinal.iSup_lt_ord ((questions (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))).trans_lt size) (cost_lt c l read))

def treeSize (t : Ordinal.{u}) : Cardinal.{u} := #(Shrink.{u} (Tree t))

theorem tree_bound [L.Structure (Tree U)] (p : t < U)
    (size : max ℵ₀ (max L.card (treeSize t)) < U.cof) :
    enlarged L (@birthday U) t < U := by
  let e := equivShrink.{u} (Tree t)
  let read : Shrink.{u} (Tree t) → Tree U := fun z =>
    ⟨(e.symm z).val,(e.symm z).property.trans p⟩
  refine local_bound (tree_ceiling (lt_of_le_of_lt (Ordinal.zero_le _) p)) read ?_ size
  intro y h
  refine ⟨e ⟨y.val,h⟩,Subtype.ext ?_⟩
  simp [read]

theorem tree_club_size [L.Structure (Tree U)] (p : 0 < U)
    (size : ∀ t < U, max ℵ₀ (max L.card (treeSize t)) < U.cof) :
    ∃ C, Club U C ∧ ∀ T ∈ C, ElementaryAt L (@birthday U) T :=
  tree_club ((le_max_left _ _).trans_lt (size _ p)) (fun _ h => tree_bound h (size _ h))

end Dissertation.Phase2.Witness.Count
