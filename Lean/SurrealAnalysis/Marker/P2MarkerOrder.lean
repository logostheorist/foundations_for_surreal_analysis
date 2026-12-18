import SurrealAnalysis.Marker.P2Marker
import SurrealAnalysis.Theories.Diagrams

/-! The countable exception in the pure strict natural order. -/
noncomputable section
namespace Dissertation.Phase2.Marker.NaturalOrder
open FirstOrder FirstOrder.Language ClusterH Cardinal

def L : Language := ⟨fun _ => Empty,fun n => n = 2 |> PLift⟩
instance str : L.Structure ℕ where
  funMap f := Empty.elim f
  RelMap := fun {n} r v => v ⟨0,by rw [r.down]; decide⟩ < v ⟨1,by rw [r.down]; decide⟩

def lt : L.Relations 2 := ⟨rfl⟩

def chain : ℕ → L.Formula (Fin 1)
  | 0 => ⊤
  | n+1 =>
    let x : L.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
    let y : L.Term (Fin 1 ⊕ Fin 1) := .var (.inr 0)
    ((chain n).relabel (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) ⊓ lt.formula ![y,x]).iExs id

theorem count (n : ℕ) (x : Fin 1 → ℕ) : (chain n).Realize x ↔ n ≤ x 0 := by
  induction n generalizing x with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain]
    rw [Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,Formula.realize_rel,ih]
    change (∃ y : Fin 1 → ℕ, n ≤ y 0 ∧ y 0 < x 0) ↔ _
    exact ⟨fun ⟨_,l,r⟩ => Nat.succ_le_of_lt (l.trans_lt r),fun h => ⟨fun _ => n,le_rfl,h⟩⟩

theorem rigid {I : Type} {a b : I → ℕ} (p : Same L a b) : a = b := by
  funext i
  have h (n) : n ≤ b i ↔ n ≤ a i :=
    (count _ _).symm.trans ((p (chain n) (fun _ => i)).trans (count _ _))
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem homogeneous : Homogeneous L ℕ ℵ₀ := by
  intro I _ a b p x
  rw [rigid p]
  exact ⟨x,fun _ _ _ => Iff.rfl⟩

theorem universal : Universal L ℕ ℵ₀ := by
  intro N _ _ model k
  have h : N ⊨ L.infiniteTheory := by
    rw [Theory.model_iff]
    exact fun φ p => (realize_iff_of_model_completeTheory ℕ N φ).mpr
      ((Theory.model_iff _).mp (model_infiniteTheory L : ℕ ⊨ L.infiniteTheory) _ p)
  haveI := (model_infiniteTheory_iff L).mp h
  exact False.elim (not_le_of_gt k (aleph0_le_mk N))

abbrev Bigger := Power (fine ℕ) ℕ

theorem omitted : ¬ Saturated L ℕ ℵ₀ := by
  intro h
  let j := diag L ℕ (fine ℕ)
  let y : Bigger := (fun n : ℕ => n)
  have m : Bigger ⊨ L.completeTheory ℕ := (j.theory_model_iff _).mp model_completeTheory
  have a : Same L (j ∘ (Empty.elim : Empty → ℕ)) Empty.elim :=
    (mapped j Empty.elim).symm
  obtain ⟨z,p⟩ := h Bigger m (by simp [aleph0_pos] : #Empty < ℵ₀) _ _ a 1 (fun _ => y)
  have big (n) : (chain n).Realize (fun _ => y) :=
    (Ultraproduct.realize_formula_cast (u := fine ℕ) (M := fun _ => ℕ) (chain n)
      (fun _ i => i)).mpr ((above n).mono fun _ l => (count _ _).mpr l)
  have r := (p (chain (z 0 + 1)) (fun _ => .inr 0)).mpr (big _)
  exact (Nat.not_succ_le_self _) ((count _ (fun _ => z 0)).mp r)

end Dissertation.Phase2.Marker.NaturalOrder
