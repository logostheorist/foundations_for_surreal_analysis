import SurrealAnalysis.LocalCuts.Trace

/-! Internal endpoints and reflected witnesses. Use the order dual for infima. -/
noncomputable section
universe u v
namespace Dissertation.B025.Endpoints
variable {K : Type u} [LinearOrder K] {X : Set K} {a t : K}

/-- A lower test and its complement, evaluated inside the declared order. -/
def belowSup (X : Set K) (t : K) := ∃ x ∈ X, t < x

theorem complement : ¬ belowSup X t ↔ t ∈ upperBounds X :=
  ⟨fun h _ hx => le_of_not_gt (fun l => h ⟨_,hx,l⟩),
    fun h ⟨_,hx,l⟩ => l.not_le (h hx)⟩

theorem separated (l : belowSup X t) (r : a ∈ upperBounds X) : t < a := by
  obtain ⟨_,hx,lt⟩ := l
  exact lt.trans_le (r hx)

theorem endpoint : IsLUB X a ↔ ∀ t, belowSup X t ↔ t < a := by
  constructor
  · intro h t
    exact ⟨fun l => separated l h.1,fun l => Classical.byContradiction fun n =>
      l.not_le (h.2 (complement.mp n))⟩
  · intro h
    exact ⟨complement.mp (fun e => lt_irrefl a ((h a).mp e)),
      fun t ht => le_of_not_gt fun l => complement.mpr ht ((h t).mpr l)⟩

theorem inf_endpoint : IsGLB X a ↔ ∀ t, (∃ x ∈ X, x < t) ↔ a < t :=
  endpoint (K := OrderDual K) (X := X) (a := a)

theorem attained (h : IsLUB X a) : a ∈ X ↔ IsGreatest X a :=
  ⟨fun k => ⟨k,h.1⟩,And.left⟩

/-- Use a fixed ambient order and test only bounds in the subdomain. -/
def LocalSup (U X : Set K) (a : K) :=
  a ∈ U ∧ a ∈ upperBounds (U ∩ X) ∧ ∀ t ∈ U, t ∈ upperBounds (U ∩ X) → a ≤ t

theorem internal {U : Set K} (ha : a ∈ U) :
    LocalSup U X a ↔ IsLUB {x : U | x.val ∈ X} (⟨a,ha⟩ : U) := by
  constructor
  · rintro ⟨_,b,d⟩
    exact ⟨fun x h => b (show x.val ∈ U ∩ X from ⟨x.property,h⟩),
      fun y h => d y.val y.property (fun z hz => @h ⟨z,hz.1⟩ hz.2)⟩
  · rintro ⟨b,d⟩
    exact ⟨ha,fun x hx => @b ⟨x,hx.1⟩ hx.2,
      fun y hy h => @d ⟨y,hy⟩ (fun z hz => h (show z.val ∈ U ∩ X from ⟨z.property,hz⟩))⟩

theorem reflect_sup {U : Set K} (h : IsLUB X a) (ha : a ∈ U) :
    LocalSup U X a ↔ ∀ t ∈ U, belowSup X t → belowSup (U ∩ X) t := by
  constructor
  · rintro ⟨_,_,m⟩ t ht l
    exact Classical.byContradiction fun n =>
      ((endpoint.mp h t).mp l).not_le (m t ht (complement.mp n))
  · intro refl
    exact ⟨ha,fun _ k => h.1 k.2,fun t ht b => le_of_not_gt fun l =>
      complement.mpr b (refl t ht ((endpoint.mp h t).mpr l))⟩

theorem isolated {U : Set K} {l r : K} (ha : a ∈ X) (la : l < a) (ar : a < r)
    (uniq : ∀ x ∈ X, l < x → x < r → x = a)
    (reflect : (∃ x ∈ X, l < x ∧ x < r) → ∃ x ∈ U ∩ X, l < x ∧ x < r) : a ∈ U := by
  obtain ⟨x,⟨hu,hx⟩,p,q⟩ := reflect ⟨a,ha,la,ar⟩
  exact (uniq x hx p q) ▸ hu

/-- Proposition 19 with genuine internal least upper bounds. -/
theorem eventual {I : Type v} [LinearOrder I] (U : I → Set K) (inc : Monotone U)
    (cover : ∀ x, ∃ i, x ∈ U i) (i : I) (h : ∀ j ≥ i, LocalSup (U j) X a) : IsLUB X a := by
  constructor
  · intro x hx
    obtain ⟨j,hj⟩ := cover x
    exact (h (max i j) (le_max_left _ _)).2.1 (show x ∈ U (max i j) ∩ X from
      ⟨inc (le_max_right _ _) hj,hx⟩)
  · intro t ht
    obtain ⟨j,hj⟩ := cover t
    exact (h (max i j) (le_max_left _ _)).2.2 t (inc (le_max_right _ _) hj)
      (fun _ hx => ht hx.2)

end Dissertation.B025.Endpoints
