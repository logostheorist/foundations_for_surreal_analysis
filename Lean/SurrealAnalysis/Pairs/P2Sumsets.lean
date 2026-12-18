import SurrealAnalysis.Pairs.P2ExponentSets

/-! §2.6, Lemmas B and C. The sumset bounds include pairs whose
contributions later cancel. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B047 Ordinal
open Scale (active coeff)
open scoped NaturalOps Classical

def pairs (X Y : Set Surreal.{u}) (a : Surreal.{u}) :=
  {p : Surreal.{u} × Surreal.{u} | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1+p.2 = a}

def onPairs (p : Scale.{u} × Scale.{u}) := (exponent p.1,exponent p.2)

theorem mem_pairs (x y a : Surreal.{u}) (p : Scale.{u} × Scale.{u}) :
    onPairs p ∈ pairs (S x) (S y) a ↔ p ∈ fiber x y (exponent.symm a) := by
  simp only [onPairs,pairs,Set.mem_setOf_eq,mem_S,fiber]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [show exponent p.1 + exponent p.2 = exponent (scaleProduct p.1 p.2) from
    (power_add _ _).symm,Equiv.apply_eq_iff_eq_symm_apply]
  exact ⟨fun h => congrArg Scale.val h,fun h => Scale.ext_val h⟩

theorem pairs_finite (x y a : Surreal.{u}) : (pairs (S x) (S y) a).Finite := by
  apply ((finite_fiber x y (exponent.symm a)).image onPairs).subset
  rintro ⟨b,d⟩ h
  let p := (exponent.symm b,exponent.symm d)
  have e : onPairs p = (b,d) := Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  exact ⟨p,(mem_pairs _ _ _ p).mp (e.symm ▸ h),e⟩

def index (x a : Surreal.{u}) := (supportScan x).before (exponent.symm a)

theorem index_lt {x a : Surreal.{u}} (h : a ∈ S x) : index x a < nu x :=
  (supportScan x).inside _ h

theorem advance {x y a b d e : Surreal.{u}} (ha : a ∈ S x) (hb : b ∈ S y)
    (h : d+e < a+b) : index x a < index x d ∨ index y b < index y e := by
  rcases lt_or_ge d a with l|l
  · exact .inl ((supportScan x).step _ _ ha (decreasing.mpr l))
  · exact .inr ((supportScan y).step _ _ hb (decreasing.mpr
      (lt_of_not_ge fun k => h.not_le (add_le_add l k))))

theorem sum_well (x y : Surreal.{u}) :
    (Set.image2 (· + ·) (S x) (S y)).WellFoundedOn (· > ·) := by
  let T := Set.image2 (· + ·) (S x) (S y)
  have h : ∀ z : T, ∃ a ∈ S x, ∃ b ∈ S y, a+b = z.val := fun z => z.property
  choose a ha b hb e using h
  apply pair_wf (fun i j : T => i > j) (fun i => index x (a i))
    (fun i => index y (b i)) (nu y) (fun i => index_lt (hb i))
  intro i j l
  exact advance (ha i) (hb i) (by rw [e,e]; exact l)

/-- A grid of representatives indexed by the whole sumset. -/
theorem sum_grid {x y z : Surreal.{u}} (h : S z = Set.image2 (· + ·) (S x) (S y)) :
    grid (nu x) (nu y) (nu z) := by
  have rep : ∀ i, ∃ a b, i < nu z → a ∈ S x ∧ b ∈ S y ∧
      a+b ∈ S z ∧ index z (a+b) = i := by
    intro i
    by_cases l : i < nu z
    · obtain ⟨e,m,k⟩ := (supportScan z).full _ l
      have w := mem_S.mpr m
      obtain ⟨a,ha,b,hb,s⟩ := show exponent e ∈ Set.image2 (· + ·) (S x) (S y) from h ▸ w
      change a+b = exponent e at s
      exact ⟨a,b,fun _ => ⟨ha,hb,s.symm ▸ w,by rw [s,index,Equiv.symm_apply_apply]; exact k⟩⟩
    exact ⟨0,0,fun hi => (l hi).elim⟩
  choose a b hab using rep
  refine ⟨index x ∘ a,index y ∘ b,fun i l =>
    ⟨index_lt (hab i l).1,index_lt (hab i l).2.1⟩,?_⟩
  intro i j l k
  obtain ⟨ai,bi,mi,ei⟩ := hab i (l.trans k)
  obtain ⟨_,_,mj,ej⟩ := hab j k
  apply advance ai bi
  apply decreasing.mp
  apply (supportScan z).ordered _ mi _ mj
  exact ei.trans_lt (l.trans_eq ej.symm)

/-- Lemma B, including the empty factors. -/
theorem sumsets {X Y : Set Surreal.{u}} {α β : Ordinal.{u}}
    (h : HasType X α) (g : HasType Y β) :
    (∃ γ, HasType (Set.image2 (· + ·) X Y) γ ∧ γ ≤ α ⨳ β) ∧
      ∀ a, (pairs X Y a).Finite := by
  obtain ⟨x,rfl,rfl⟩ := support_type_iff.mp h
  obtain ⟨y,rfl,rfl⟩ := support_type_iff.mp g
  obtain ⟨z,hz⟩ := realize_set _ (sum_well x y)
  exact ⟨⟨nu z,support_type_iff.mpr ⟨z,hz,rfl⟩,product_bound _ _ _ (sum_grid hz)⟩,
    pairs_finite x y⟩

/-- Lemma C, with ordinary exponents as the two indices. -/
theorem coefficient_rules (x y a : Surreal.{u}) :
    c (x+y) a = c x a + c y a ∧
    c (x*y) a = ∑ p ∈ (pairs_finite x y a).toFinset, c x p.1 * c y p.2 := by
  constructor
  · simp [c,Scale.coeff_add]
  · unfold c
    rw [convolution]
    apply Finset.sum_bij (fun p _ => onPairs p)
    · intro p hp
      simpa only [Set.Finite.mem_toFinset,mem_pairs] using hp
    · intro p _ q _ e
      exact Prod.ext (exponent.injective (congrArg Prod.fst e))
        (exponent.injective (congrArg Prod.snd e))
    · rintro ⟨b,d⟩ h
      let p := (exponent.symm b,exponent.symm d)
      have e : onPairs p = (b,d) := Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
      refine ⟨p,?_,e⟩
      rw [Set.Finite.mem_toFinset,← mem_pairs,e]
      exact (Set.Finite.mem_toFinset _).mp h
    · intro p _
      simp [onPairs]

theorem support_rules (x y : Surreal.{u}) :
    S (x+y) ⊆ S x ∪ S y ∧ S (x*y) ⊆ Set.image2 (· + ·) (S x) (S y) := by
  refine ⟨fun _ h => active_add x y h,?_⟩
  intro a ha
  obtain ⟨e,he,f,hf,h⟩ := product_support (e := exponent.symm a) (x := x) (y := y) ha
  exact ⟨_,mem_S.mpr he,_,mem_S.mpr hf,
    ((mem_pairs x y a (e,f)).mpr ⟨he,hf,h⟩).2.2⟩

end Dissertation.Phase2.Measures
