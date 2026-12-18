import SurrealAnalysis.Exponential.P2SignHG
import SurrealAnalysis.Runs.P2SignReal

/-! Exact syntax of the two entire permutations and the positive-range
inverse example. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Growth
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.Inverse Dissertation.LeaderGraph
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Compounds Compounds.Syntax

def test (a : Surreal.{u}) : Pol 1 :=
  let d := Polynomial.sub (line (.lit 0) (fun _ => .lit 1)) (.lit a)
  .sub (.lit 0) (.mul d d)

variable {I : Type u} (a : I → Surreal.{u})

theorem test_value (x : Inputs.{u} 1) (v : Supply 1) (i : I) :
    (plain (test (a i))).value ids (liftOne (hit a)) x v = leftValue a (x 0) i := by
  rw [plain_value]
  simp [test,Polynomial.value,Affine.value,ids,leftValue]

theorem hit_generated : Generated (liftOne (hit a)) := by
  apply generated_plain (l := fun i => test (a i)) (r := fun _ : PEmpty.{u+1} => .lit 0) (by decide)
  intro x C p
  convert indicator_cut a (x 0) using 2
  unfold Eval.output Rule.eval bounds
  dsimp only
  congr 1
  · ext y
    rw [option_iff]
    constructor
    · rintro ⟨i,v,_,rfl⟩
      exact ⟨i,(test_value a x v i).symm⟩
    rintro ⟨i,rfl⟩
    refine ⟨i,fun _ => 0,?_,test_value a x _ i⟩
    simp [Allowed,plain,test,Fraction.slots,line,Polynomial.slots,Affine.slots]
  · ext y
    rw [option_iff]
    exact ⟨fun ⟨i,_⟩ => (nomatch i),fun h => False.elim h⟩

theorem permutations : Generated (liftOne forward.{u}) ∧ Generated (liftOne backward.{u}) := by
  have m (b : ℕ → Surreal.{u}) : Generated (liftOne (mark b)) :=
    hit_generated (fun i : ULift.{u} ℕ => b i.down)
  exact ⟨Generated.sub (Generated.sub (Generated.add (.coord 0) (m low))
      (Generated.mul (.literal E) (m (fun _ => E)))) (m (next high)),
    Generated.add (Generated.add (Generated.sub (.coord 0) (m (next low)))
      (Generated.mul (.literal E) (m (fun _ => 0)))) (m high)⟩

theorem backward_image : backward '' tree (eps.{u} 0) = tree (eps 0) ∪ {E} := by
  ext y
  constructor
  · rintro ⟨x,t,rfl⟩
    by_cases e : x = 0
    · exact .inr (e.symm ▸ backward_zero)
    exact .inl (backward_except (eps_limit 0) t e)
  rintro (t|t)
  · exact ⟨forward y,forward_preserves (eps_limit 0) y t,(inverse_identities y).1⟩
  exact ⟨0,by change length _ < _; rw [length_zero]; exact phi_pos zero_lt_one _,
    backward_zero.trans (Set.mem_singleton_iff.mp t).symm⟩

theorem later {T : Ordinal.{u}} (lim : IsLimit T) (lt : eps 0 < T) :
    forward '' tree T = tree T ∧ backward '' tree T = tree T := by
  have hf := forward_preserves lim
  have hb := backward_preserves lim lt
  constructor
  · exact Set.Subset.antisymm (by rintro _ ⟨x,t,rfl⟩; exact hf x t)
      (fun y t => ⟨backward y,hb _ t,(inverse_identities y).2⟩)
  exact Set.Subset.antisymm (by rintro _ ⟨x,t,rfl⟩; exact hb x t)
    (fun y t => ⟨forward y,hf _ t,(inverse_identities y).1⟩)

theorem zeta_images (d : Ordinal.{u}) :
    forward '' tree (zeta d) = tree (zeta d) ∧ backward '' tree (zeta d) = tree (zeta d) := by
  apply later _ ((eps_zero_lt_eps_one.trans eps_one_lt_H).trans_le
    ((phi_normal 2).monotone (Ordinal.zero_le d)))
  have eq : eps (zeta d) = zeta d := phi_fixed (a := 2) (b := 1) (by norm_num) d
  rw [← show eps (zeta d) = phi 2 d from eq]
  exact eps_limit (zeta d)

theorem proper : Generated (liftOne (h.{u} ∘ forward)) ∧
    InverseOn positives (h.{u} ∘ forward) (backward ∘ g) ∧
    VR (h.{u} ∘ forward) = 0 ∧ BVR (h.{u} ∘ forward) = 0 ∧
    VR (restrictZero positives (backward ∘ g.{u})) = 1 ∧
    BVR (restrictZero positives (backward ∘ g.{u})) = 1 :=
  ⟨Generated.compose (f := liftOne h) (g := liftOne forward) h_generated permutations.1,proper_inverse inverse,
    proper_ranks h_canonical g_canonical⟩

theorem test_inverse : (backward ∘ g.{u}) (omegaMap (-1)) = E := proper_target g_canonical

theorem test_birth : length (omegaMap.{u} (-1)) = omega0 ∧
    omega0 < eps.{u} 0 := by
  have a : length (-1 : Surreal.{u}) = 1 := by
    rw [length_neg,← emb_unit,length_ordinal]
  have b := omega_upper (-1 : Surreal.{u})
  rw [a,opow_one] at b
  refine ⟨le_antisymm b (Facts.scale_infinite (by norm_num)),?_⟩
  rw [← opow_one omega0]
  exact ((isNormal_opow one_lt_omega0).strictMono (one_lt_phi zero_lt_one _)).trans_eq
    (eps_omega_fixed 0)

variable {D : Set Surreal.{u}} {f r : Unary.{u}} (i : InverseOn D f r)
include i

theorem both_zero : BVR f = 0 ∧ BVR (restrictZero D r) = 0 ↔
    ∀ d, f '' tree (eps d) = D ∩ tree (eps d) := by
  rw [zero_bvr,zero_bvr,← forall_and]
  exact forall_congr' fun d => i.image_iff (phi_pos zero_lt_one d)

theorem witness {y : Surreal.{u}} (m : y ∈ D) :
    IsLeast {b | ∃ x, f x = y ∧ length x = b} (length (r y)) := by
  refine ⟨⟨_,i.right y m,rfl⟩,?_⟩
  rintro _ ⟨x,rfl,rfl⟩
  rw [i.left]

theorem trace_iff {y : Surreal.{u}} (m : y ∈ D) (T : Ordinal.{u}) :
    r y ∈ tree T ↔ ∃ x ∈ tree T, f x = y := by
  constructor
  · intro t
    exact ⟨_,t,i.right _ m⟩
  rintro ⟨x,t,rfl⟩
  rwa [i.left]

end Dissertation.Phase2.Signs.Growth
