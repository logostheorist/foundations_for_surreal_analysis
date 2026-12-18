import SurrealAnalysis.Transfer.P2MarkedSpan

/-! The selected example over the rational constants. Work in ordered
fields with the canonical rational map and identity interpreted literally.
Only the comparisons and separation identity constrain the two symbols. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language
variable {K F : Type*} [LinearOrderedField K] [LinearOrderedField F]

def Selected (P U : K → K) :=
  B064.laws P U ∧ Monotone U ∧
  ∀ x (n : ℕ), U (x-n) * U (n-x) - 1 < P x

theorem selected_scale {d : K} (h : 0 < d) : Selected (B064.mark d) B064.step := by
  refine ⟨(B064.scaled _ h).1,?_,(B064.scaled _ h).2.2⟩
  intro a b l
  unfold B064.step
  split <;> split <;> first | exact le_rfl | exact zero_le_one | linarith

theorem no_joint (P : F → F) (f g : K →+* F)
    (a : ∀ x, f (B064.mark 1 x) = P (f x))
    (b : ∀ x, g (B064.mark 2 x) = P (g x)) : False := by
  have u := a 0
  have v := b 0
  rw [(B064.scaled 1 zero_lt_one).2.1,map_zero,map_one] at u
  rw [(B064.scaled 2 (by norm_num)).2.1,map_zero,map_ofNat] at v
  exact B064.incompatible_constants P u.symm v.symm

theorem selected_excludes {D : Type v} [language.{u}.Structure D]
    (P U : K → K) (p : Selected P U) (f : D → K)
    (windows : ∀ k x, Hit.{u} k x → ∃ y, P y = 1 ∧
      (k : K) < 4 * (y - f x) ∧ 4 * (y - f x) < (k : K)+1) :
    D ⊨ sentence exclude.{u} := by
  apply exclude_iff.mpr
  intro x l r
  obtain ⟨y,m,a,b⟩ := windows 0 x l
  obtain ⟨z,n,c,d⟩ := windows 1 x r
  norm_num at a b c d
  exact B064.disjoint P U p.1 (f x) y z m n
    (by linarith) (by linarith) (by linarith) (by linarith)

theorem auto_terms (f : K ≃+* K) (p : StrictMono f) {n : ℕ}
    (e : Expr n) (x : Fin n → K) : f (e.run x) = e.run (f ∘ x) :=
  e.map f.toRingHom p x

end Dissertation.Phase2.Witness.Naturals
