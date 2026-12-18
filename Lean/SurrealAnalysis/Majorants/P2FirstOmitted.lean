import SurrealAnalysis.Majorants.P2OrdinalRounding

/-! §4.1, alphanulldef. The ordinal power may coincide with an
existing term of the head. All additions of values are surreal. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Majorants
open Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta Dissertation.Phase2.Truncations
open Scale (coeff)
open Ordinal _root_.Order
open scoped Classical NaturalOps
local notation "ι" => Ordinal.toSurreal

theorem round_exponent {x : Surreal.{u}} {e : Scale.{u}} (a : Above e x (H x))
    (z : ∀ d : Scale.{u}, d.val ≤ e.val → coeff (H x) d = 0)
    (p : 0 < coeff x e) (bad : ¬IsOrd (power e)) :
    alpha x = head x ♯ (omega0 ^ alpha (power e)) := by
  have l : e.val < (nextPower e).val := by
    rw [← power_lt,next_spec]
    exact lt_of_le_of_ne (major _) (fun h => bad ⟨_,h⟩)
  suffices alpha x = rounded x e 1 by simpa [rounded] using this
  apply le_antisymm
  · apply least
    have t := same_above x e 1
    apply le_of_lt
    apply compare_coeff (e := nextPower e) (fun d k => (a d (l.trans k)).trans (t d k))
    rw [at_next,a _ l,Nat.cast_one]
    exact lt_add_one _
  by_contra! w
  have u : H x < x := compare_coeff (fun d h => (a d h).symm) ((z e le_rfl).trans_lt p)
  have hy : H x ≤ ι (alpha x) := u.le.trans (major x)
  obtain ⟨b,m⟩ := between_coeff (e := e) (n := 1) z hy w
  have eq : coeff (ι (alpha x)) (nextPower e) = coeff (H x) (nextPower e) := by
    have lower : coeff (H x) (nextPower e) ≤ coeff (ι (alpha x)) (nextPower e) :=
      monotone_coeff (fun d k => (b d k).symm) hy
    obtain ⟨i,r,_⟩ := ord_coeff (alpha x) (nextPower e)
    obtain ⟨j,s,_⟩ := ord_coeff (head x) (nextPower e)
    unfold H at m ⊢
    rw [r,s,Nat.cast_one] at m
    apply le_antisymm _ lower
    rw [r,H,s]
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (by exact_mod_cast m : i < j+1))
  apply (major x).not_lt
  apply compare_coeff (e := e)
  · intro d g
    refine Eq.trans ?_ (a d g).symm
    rcases lt_trichotomy d.val (nextPower e).val with t|t|t
    · exact (below_next g.le t _).trans (below_next g.le t (head x)).symm
    · exact Scale.ext_val t ▸ eq
    · exact b d t
  exact (below_next le_rfl l (alpha x)).trans_lt p

theorem first_omitted (x : Surreal.{u}) (i : (form x).Ix) (hi : i.val = nHead x) :
    let y := (form x).exponent i
    let r := (form x).scalar i
    (¬IsOrd y → 0 < r → ι (alpha x) = H x + omegaMap (ι (alpha y))) ∧
    (IsOrd y → 0 < r → (¬∃ n : ℕ, r = n) ∧
      ι (alpha x) = H x + omegaMap y * ι (alpha (real r))) ∧
    (r < 0 → ι (alpha x) = H x) := by
  let e := (form x).scale i
  have h : (form x).Initial i.val (H x) := by rw [hi];exact (ord_prefix x).2
  have k := initial x
  have eq : power e = (form x).exponent i := (form x).index_power i
  have t : coeff x e = (form x).scalar i := k.at_index i i.property
  have b : ¬Good (power e) (coeff x e) := by rw [eq,t];exact omitted i hi
  have a : Above e x (H x) := h.before (i := i) k i.property.le
  have z : ∀ d : Scale.{u}, d.val ≤ e.val → coeff (H x) d = 0 :=
    fun _ l => h.off (i := i) l
  dsimp only
  rw [← eq,← t]
  refine ⟨fun g p => ?_,fun g p => ⟨?_,?_⟩,fun neg => ?_⟩
  · rw [round_exponent a z p g,emb_add,Passing.omega_ordinal,H]
  · rintro ⟨n,r⟩
    exact b ⟨g,n,by rw [r] at p;exact_mod_cast p,r⟩
  · rw [round_coeff a z p g b,emb_add,emb_mul,H,← Passing.omega_ordinal]
    obtain ⟨j,hj⟩ := g
    rw [hj,fixed]
  · rw [negative_case a (z _ le_rfl) neg,H]

theorem all_cases (x : Surreal.{u}) :
    (nHead x = nu x ∧ ι (alpha x) = H x ∧ H x = x) ∨
    ∃ i : (form x).Ix, i.val = nHead x ∧
      ((¬IsOrd ((form x).exponent i) ∧ 0 < (form x).scalar i) ∨
       (IsOrd ((form x).exponent i) ∧ 0 < (form x).scalar i ∧
        ¬∃ n : ℕ, (form x).scalar i = n) ∨ (form x).scalar i < 0) := by
  rcases (ord_prefix x).1.eq_or_lt with h|h
  · exact .inl ⟨h,exhausted x h⟩
  let i : (form x).Ix := ⟨_,h⟩
  refine .inr ⟨i,rfl,?_⟩
  rcases ((form x).nonzero i).lt_or_lt with p|p
  · exact .inr (.inr p)
  by_cases g : IsOrd ((form x).exponent i)
  · exact .inr (.inl ⟨g,p,((first_omitted x i rfl).2.1 g p).1⟩)
  · exact .inl ⟨g,p⟩

end Dissertation.Phase2.Majorants
