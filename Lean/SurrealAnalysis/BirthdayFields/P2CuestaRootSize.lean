import SurrealAnalysis.Fields.P2CuestaRealHull

/-! Cardinal cost of the relative root closure, omitting the prefix rule.
No birthday estimate for polynomial roots enters this construction. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
open Polynomial Cardinal
open Dissertation.Phase2.Witness.Hull (RootClosed Over)
variable {S T : Set Surreal.{u}} {κ : Cardinal.{u+1}}

theorem cover_omega (inf : ℵ₀ ≤ κ) (f : ℕ → Set Surreal.{u}) (h : ∀ i, #(f i) ≤ κ) :
    #(⋃ i, f i : Set Surreal) ≤ κ := by
  have t := Cardinal.mk_iUnion_le_lift f
  simp only [Cardinal.lift_uzero,mk_nat,lift_aleph0] at t
  exact t.trans ((mul_le_mul' inf (ciSup_le' h)).trans_eq (Cardinal.mul_eq_self inf))

theorem card_pair (inf : ℵ₀ ≤ κ) (s : #S ≤ κ) (t : #T ≤ κ) :
    #(S ∪ T : Set Surreal) ≤ κ :=
  (mk_union_le _ _).trans ((add_le_add s t).trans_eq (Cardinal.add_eq_self inf))

theorem polynomial_count (inf : ℵ₀ ≤ κ) (s : #S ≤ κ) :
    #{p : Polynomial Surreal.{u} // Over S p} ≤ κ := by
  let A : Set Surreal.{u} := insert 0 S
  have m : #A ≤ κ := mk_insert_le.trans
    ((add_le_add s (one_lt_aleph0.le.trans inf)).trans_eq (Cardinal.add_eq_self inf))
  let P := {p : Polynomial Surreal.{u} // Over S p}
  have mem (p : P) (i) : p.val.coeff i ∈ A := by
    by_cases e : p.val.coeff i = 0
    · exact Or.inl e
    exact Or.inr (p.property i (mem_support_iff.2 e))
  let f (p : P) := List.ofFn (fun j : Fin (p.val.natDegree+1) => (⟨_,mem p j.val⟩ : A))
  have inj : Function.Injective f := by
    intro p q e
    have d := congrArg List.length e
    simp only [f,List.length_ofFn] at d
    apply Subtype.ext
    apply Polynomial.ext
    intro j
    by_cases h : j < p.val.natDegree+1
    · have l : j < (f p).length := by simpa [f]
      have r : j < (f q).length := by rwa [← e]
      have k : (f p)[j] = (f q)[j] := by simp only [e]
      simp only [f,List.getElem_ofFn] at k
      exact congrArg Subtype.val k
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.val.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : q.val.natDegree < j)]
  exact (mk_le_of_injective inj).trans ((mk_list_le_max _).trans (max_le inf m))

def allRoots (S : Set Surreal.{u}) : Set Surreal.{u} :=
  ⋃ p : {p : Polynomial Surreal.{u} // Over S p}, (p.val.roots.toFinset : Set Surreal)

theorem roots_count (inf : ℵ₀ ≤ κ) (s : #S ≤ κ) : #(allRoots S) ≤ κ := by
  apply (mk_iUnion_le _).trans
  refine (mul_le_mul' (polynomial_count inf s) (ciSup_le' ?_)).trans_eq (Cardinal.mul_eq_self inf)
  intro p
  exact (Cardinal.lt_aleph0_of_finite _).le.trans inf

def expand (S : Set Surreal.{u}) : Set Surreal.{u} :=
  S ∪ ({0} ∪ ({1} ∪ ((Neg.neg '' S) ∪ ((Inv.inv '' S) ∪
    (Set.range (fun t : S × S => t.1.val + t.2.val) ∪
    (Set.range (fun t : S × S => t.1.val * t.2.val) ∪ allRoots S))))))

theorem expand_count (inf : ℵ₀ ≤ κ) (s : #S ≤ κ) : #(expand S) ≤ κ := by
  have unit (x : Surreal.{u}) : #({x} : Set Surreal) ≤ κ :=
    (mk_singleton _).trans_le (one_lt_aleph0.le.trans inf)
  have prod : #(S × S) ≤ κ := by
    rw [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' s s).trans_eq (Cardinal.mul_eq_self inf)
  exact card_pair inf s (card_pair inf (unit _) (card_pair inf (unit _)
    (card_pair inf (mk_image_le.trans s) (card_pair inf (mk_image_le.trans s)
    (card_pair inf (mk_range_le.trans prod) (card_pair inf (mk_range_le.trans prod)
    (roots_count inf s)))))))

def fieldStage (S : Set Surreal.{u}) : ℕ → Set Surreal.{u}
  | 0 => S
  | n+1 => expand (fieldStage S n)

theorem fieldStage_mono (S : Set Surreal.{u}) : Monotone (fieldStage S) :=
  monotone_nat_of_le_succ (fun _ _ m => Or.inl m)

theorem rootHull_count (inf : ℵ₀ ≤ κ) (s : #S ≤ κ) : #(rootHull S) ≤ κ := by
  let U := ⋃ n, fieldStage S n
  have i (n : ℕ) : fieldStage S n ⊆ U := Set.subset_iUnion _ n
  have c : #U ≤ κ := by
    apply cover_omega inf
    intro n
    induction n with
    | zero => exact s
    | succ n ih => exact expand_count inf ih
  have m (x : Surreal.{u}) (h : x ∈ U) : ∃ n, x ∈ fieldStage S n := Set.mem_iUnion.1 h
  have common (x y : Surreal.{u}) (h : x ∈ U) (k : y ∈ U) :
      ∃ n, x ∈ fieldStage S n ∧ y ∈ fieldStage S n := by
    obtain ⟨a,l⟩ := m x h
    obtain ⟨b,r⟩ := m y k
    exact ⟨max a b,fieldStage_mono S (le_max_left _ _) l,fieldStage_mono S (le_max_right _ _) r⟩
  let B : Subfield Surreal.{u} := {
    carrier := U
    zero_mem' := i 1 (.inr (.inl rfl))
    one_mem' := i 1 (.inr (.inr (.inl rfl)))
    neg_mem' := by
      intro x h
      obtain ⟨n,l⟩ := m x h
      exact i (n+1) (.inr (.inr (.inr (.inl ⟨x,l,rfl⟩))))
    inv_mem' := by
      intro x h
      obtain ⟨n,l⟩ := m x h
      exact i (n+1) (.inr (.inr (.inr (.inr (.inl ⟨x,l,rfl⟩)))))
    add_mem' := by
      intro x y h k
      obtain ⟨n,l,r⟩ := common x y h k
      exact i (n+1) (.inr (.inr (.inr (.inr (.inr (.inl ⟨(⟨x,l⟩,⟨y,r⟩),rfl⟩))))))
    mul_mem' := by
      intro x y h k
      obtain ⟨n,l,r⟩ := common x y h k
      exact i (n+1) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(⟨x,l⟩,⟨y,r⟩),rfl⟩))))))) }
  have b : RootClosed B := by
    intro p nz h y e
    have all (j : ℕ) : ∃ n, j ∈ p.support → p.coeff j ∈ fieldStage S n := by
      by_cases a : j ∈ p.support
      · obtain ⟨n,l⟩ := m _ (h j a)
        exact ⟨n,fun _ => l⟩
      · exact ⟨0,fun k => False.elim (a k)⟩
    choose stage k using all
    let n := p.support.sup stage
    have over : Over (fieldStage S n) p :=
      fun j u => fieldStage_mono S (Finset.le_sup (f := stage) u) (k j u)
    have z : y ∈ allRoots (fieldStage S n) :=
      Set.mem_iUnion.2 ⟨⟨p,over⟩,Multiset.mem_toFinset.2 ((mem_roots nz).2 e)⟩
    exact i (n+1) (.inr (.inr (.inr (.inr (.inr (.inr (.inr z)))))))
  exact (mk_le_mk_of_subset (s := (rootHull S : Set Surreal)) (t := U)
    (fun _ h => rootHull_le (S := S) (show S ⊆ (B : Set Surreal) from i 0) b h)).trans c

end Dissertation.Phase2.Cuesta.Ehrlich
