import SurrealAnalysis.Initial.Intervals
import Mathlib.SetTheory.Ordinal.Exponential

open Ordinal Order Set
universe u v
namespace ClusterH
variable {X : Type v} [LinearOrder X]

/-- Inputs from canonical sign representation. The last condition is needed
only for initial images. The predicate inc includes equality. -/
structure Tree (X : Type v) [LinearOrder X] where
  day : X → Ordinal.{u}
  L : X → Set X
  R : X → Set X
  inc : X → X → Prop
  small : ∀ x, Small.{u} (L x ∪ R x : Set X)
  earlier : ∀ x y, y ∈ L x ∪ R x → day y < day x
  between : ∀ x, x ∈ B107.gap (L x) (R x)
  cone : ∀ x y, y ∈ B107.gap (L x) (R x) → inc x y

variable (T : Tree.{u} X)

/-- B063. The stages here are the expanded images. The cut may be
realized later and the construction does not need continuity. -/
theorem exhaust (S : Ordinal.{u} → Set X) (grow : Monotone S)
    (initial : ∀ i x y, T.inc x y → y ∈ S i → x ∈ S i)
    (realize : ∀ i x, T.L x ∪ T.R x ⊆ S i →
      ∃ j ≥ i, ∃ y ∈ S j, y ∈ B107.gap (T.L x) (T.R x)) :
    ∀ x, ∃ i, x ∈ S i := by
  suffices h : ∀ d, ∀ x, T.day x = d → ∃ i, x ∈ S i from fun x => h _ x rfl
  intro d
  induction d using Ordinal.lt_wf.induction with
  | h d ih =>
    rintro x rfl
    let P := T.L x ∪ T.R x
    haveI : Small.{u} P := T.small x
    have prior : ∀ y : P, ∃ i, y.val ∈ S i :=
      fun y => ih _ (T.earlier x y y.property) _ rfl
    choose stage hs using prior
    have cover : P ⊆ S (iSup stage) :=
      fun y hy => grow (Ordinal.le_iSup stage ⟨y,hy⟩) (hs ⟨y,hy⟩)
    obtain ⟨j,_,y,hy,cut⟩ := realize _ _ cover
    exact ⟨j,initial j x y (T.cone x y cut) hy⟩

/-- B107. Completeness internal to a prefix-closed image forces fullness. -/
theorem full_image (S : Set X) (initial : ∀ x y, T.inc x y → y ∈ S → x ∈ S)
    (c : ∀ L R : Set X, Small.{u} (L ∪ R : Set X) → L ∪ R ⊆ S →
      (∀ a ∈ L, ∀ b ∈ R, a < b) → ∃ y ∈ S, y ∈ B107.gap L R) : S = Set.univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨_,hx⟩ := exhaust T (fun _ => S) (fun _ _ _ => Subset.rfl) (fun _ => initial)
    (fun i z h => ⟨i,le_rfl,c _ _ (T.small z) h (fun a ha b hb =>
      lt_trans ((T.between z).1 a ha) ((T.between z).2 b hb))⟩) x
  exact hx

theorem finite_cut [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X] [Nonempty X]
    (l r : Finset X) (sep : ∀ a ∈ l, ∀ b ∈ r, a < b) :
    ∃ x, (∀ a ∈ l, a < x) ∧ (∀ b ∈ r, x < b) := by
  rcases l.eq_empty_or_nonempty with h|hl
  · subst l
    rcases r.eq_empty_or_nonempty with h|hr
    · subst r
      exact ⟨Classical.arbitrary X,by simp,by simp⟩
    obtain ⟨x,hx⟩ := exists_lt (r.min' hr)
    exact ⟨x,by simp,fun b hb => hx.trans_le (Finset.min'_le _ _ hb)⟩
  rcases r.eq_empty_or_nonempty with h|hr
  · subst r
    obtain ⟨x,hx⟩ := exists_gt (l.max' hl)
    exact ⟨x,fun a ha => (Finset.le_max' _ _ ha).trans_lt hx,by simp⟩
  obtain ⟨x,hx,hy⟩ := exists_between (sep _ (l.max'_mem hl) _ (r.min'_mem hr))
  exact ⟨x,fun a ha => (Finset.le_max' _ _ ha).trans_lt hx,
    fun b hb => hy.trans_le (Finset.min'_le _ _ hb)⟩

theorem omitted_upper {Y : Type*} (f : Y → X) (cof : ∀ x, ∃ y, x ≤ f y) :
    ¬ ∃ x, ∀ y, f y < x := by
  rintro ⟨x,h⟩
  obtain ⟨y,p⟩ := cof x
  exact not_lt_of_ge p (h y)

/-- Combine operation outputs and required witness tuples into requests.
The bound may depend arbitrarily on the input height. -/
theorem stages {D W : Type*} (d : D → Ordinal.{u}) (w : W → Ordinal.{u})
    (realizes : D → W → Prop) (bound : Ordinal.{u} → Ordinal.{u})
    (localBound : ∀ t a, d a < t → ∃ y, realizes a y ∧ w y < bound t)
    (start : Ordinal.{u}) :
    ∃ T > start, ω ^ T = T ∧ ∀ a, d a < T → ∃ y, realizes a y ∧ w y < T := by
  let f : ℕ → Ordinal.{u} :=
    Nat.rec start (fun _ t => max (succ t) (max (bound t) (ω ^ t)))
  have e (n : ℕ) : f (n+1) = max (succ (f n)) (max (bound (f n)) (ω ^ f n)) := rfl
  have m (n : ℕ) := (e n).symm.le.trans (Ordinal.le_iSup f (n+1))
  have norm := isNormal_opow (one_lt_omega0.{u})
  refine ⟨iSup f,(lt_succ (f 0)).trans_le ((le_max_left _ _).trans (m 0)),
    le_antisymm ?_ norm.le_apply,?_⟩
  · rw [norm.map_iSup]
    exact Ordinal.iSup_le fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (m n))
  · intro a ha
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup.mp ha
    obtain ⟨y,r,hy⟩ := localBound _ _ hn
    exact ⟨y,r,hy.trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans (m n)))⟩

theorem cofinal_transfer {D W : Type*} (d : D → Ordinal.{u}) (r : D → W → Prop)
    (cof : ∀ t, ∃ T > t, ∀ a, d a < T → ∃ y, r a y) : ∀ a, ∃ y, r a y := by
  intro a
  obtain ⟨_,h,q⟩ := cof (d a)
  exact q a h
end ClusterH
