import Mathlib.SetTheory.Ordinal.Arithmetic

/-! B107. Small sides, possibly large underlying order. -/
open Set Ordinal Order
universe u v
namespace B107
variable {A : Type v} [LinearOrder A]

def gap (L R : Set A) : Set A :=
  {x | (∀ a ∈ L, a < x) ∧ (∀ b ∈ R, x < b)}

def Complete (A : Type v) [LinearOrder A] : Prop :=
  ∀ L R : Set A, Small.{u} L → Small.{u} R →
    (∀ a ∈ L, ∀ b ∈ R, a < b) → (gap L R).Nonempty

def Nested (A : Type v) [LinearOrder A] : Prop :=
  ∀ (o : Ordinal.{u}) (L R : Iio o → Set A),
    (∀ i, Small.{u} (L i) ∧ Small.{u} (R i) ∧ (L i).Nonempty ∧
      (R i).Nonempty ∧ (gap (L i) (R i)).Nonempty) →
    (∀ i j, i ≤ j → gap (L j) (R j) ⊆ gap (L i) (R i)) →
    ∃ x, ∀ i, x ∈ gap (L i) (R i)

theorem nested_of_complete (c : Complete.{u} A) : Nested.{u} A := by
  intro o L R h d
  haveI : ∀ i, Small.{u} (L i) := fun i => (h i).1
  haveI : ∀ i, Small.{u} (R i) := fun i => (h i).2.1
  obtain ⟨x,l,r⟩ := c (⋃ i, L i) (⋃ i, R i) (small_iUnion L) (small_iUnion R) (by
    intro a ha b hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    obtain ⟨z,hz⟩ := (h (max i j)).2.2.2.2
    exact lt_trans ((d i _ (le_max_left i j) hz).1 a hi)
      ((d j _ (le_max_right i j) hz).2 b hj))
  exact ⟨x, fun i => ⟨fun a ha => l a (mem_iUnion.mpr ⟨i,ha⟩),
    fun b hb => r b (mem_iUnion.mpr ⟨i,hb⟩)⟩⟩

theorem dual_nested (h : Nested.{u} A) : Nested.{u} Aᵒᵈ := by
  intro o L R e d
  obtain ⟨x,hx⟩ := h o R L (fun i => by
    obtain ⟨l,r,a,b,y,p,q⟩ := e i
    exact ⟨r,l,b,a,y,q,p⟩) (by
      intro i j ij z hz
      have dz := d i j ij (a := z) ⟨hz.2,hz.1⟩
      exact ⟨dz.2,dz.1⟩)
  exact ⟨x,fun i => ⟨(hx i).2,(hx i).1⟩⟩

/-- Combine single lower constraints over fixed nonempty upper bounds. -/
theorem combine (h : Nested.{u} A) (L R : Set A) (s : Small.{u} L)
    (t : Small.{u} R) (l : L.Nonempty) (r : R.Nonempty)
    (each : ∀ a ∈ L, ∃ z, a < z ∧ ∀ b ∈ R, z < b) :
    (gap L R).Nonempty := by
  obtain ⟨a,ha⟩ := l
  let f : L → Ordinal.{u} := fun x => typein WellOrderingRel (equivShrink.{u} L x)
  have inj : Function.Injective f :=
    (typein_injective WellOrderingRel).comp (equivShrink.{u} L).injective
  let B := fun o => insert a (Subtype.val '' {x : L | f x < o})
  have bs : ∀ o, Small.{u} (B o) := by
    intro o
    dsimp [B]
    infer_instance
  have step : ∀ o, (gap (B o) R).Nonempty := by
    intro o
    induction o using Ordinal.limitRecOn with
    | H₁ =>
      obtain ⟨z,az,hz⟩ := each a ha
      refine ⟨z,?_,hz⟩
      rintro b (rfl|⟨x,hx,rfl⟩)
      · exact az
      · exact (not_lt_of_ge (Ordinal.zero_le (f x)) hx).elim
    | H₂ o ih =>
      obtain ⟨z,hz,zr⟩ := ih
      by_cases occ : ∃ x, f x = o
      · obtain ⟨x,hx⟩ := occ
        obtain ⟨w,xw,wr⟩ := each x x.property
        refine ⟨max z w,?_,fun b hb => max_lt (zr b hb) (wr b hb)⟩
        rintro b (rfl|⟨y,hy,rfl⟩)
        · exact lt_of_lt_of_le (hz _ (Or.inl rfl)) (le_max_left _ _)
        rcases (lt_succ_iff.mp (show f y < succ o from hy)).lt_or_eq with p|p
        · exact lt_of_lt_of_le (hz _ (Or.inr ⟨y,p,rfl⟩)) (le_max_left _ _)
        · rw [inj (p.trans hx.symm)]
          exact lt_of_lt_of_le xw (le_max_right _ _)
      · refine ⟨z,?_,zr⟩
        rintro b (rfl|⟨y,hy,rfl⟩)
        · exact hz _ (Or.inl rfl)
        exact hz _ (Or.inr ⟨y,(lt_succ_iff.mp (show f y < succ o from hy)).lt_of_ne
          (fun p => occ ⟨y,p⟩),rfl⟩)
    | H₃ o lim ih =>
      obtain ⟨z,hz⟩ := h o (fun i => B i.val) (fun _ => R)
        (fun i => ⟨bs _,t,⟨a,Or.inl rfl⟩,r,ih _ i.property⟩) (by
          intro i j ij y hy
          refine ⟨?_,hy.2⟩
          rintro b (rfl|⟨x,hx,rfl⟩)
          · exact hy.1 _ (Or.inl rfl)
          exact hy.1 _ (Or.inr ⟨x,lt_of_lt_of_le (show f x < i.val from hx) ij,rfl⟩))
      have base := hz ⟨0,lim.pos⟩
      refine ⟨z,?_,base.2⟩
      rintro b (rfl|⟨x,hx,rfl⟩)
      · exact base.1 _ (Or.inl rfl)
      exact (hz ⟨succ (f x),lim.succ_lt (show f x < o from hx)⟩).1 _ (Or.inr ⟨x,lt_succ (f x),rfl⟩)
  obtain ⟨y,hy,yr⟩ := step (type (WellOrderingRel (α := Shrink.{u} L)))
  exact ⟨y, fun b hb => hy b (Or.inr ⟨⟨b,hb⟩,typein_lt_type _ _,rfl⟩),yr⟩

theorem characterization :
    Complete.{u} A ↔
    (∀ a b : A, a < b → ∃ x, a < x ∧ x < b) ∧
    (∀ L : Set A, Small.{u} L → ∃ x, ∀ a ∈ L, a < x) ∧
    (∀ R : Set A, Small.{u} R → ∃ x, ∀ b ∈ R, x < b) ∧ Nested.{u} A := by
  constructor
  · intro c
    refine ⟨?_,?_,?_,nested_of_complete c⟩
    · intro a b ab
      obtain ⟨x,l,r⟩ := c {a} {b} (by infer_instance) (by infer_instance) (by simpa using ab)
      exact ⟨x,l a rfl,r b rfl⟩
    · intro L s
      obtain ⟨x,l,_⟩ := c L ∅ s (by infer_instance) (by simp)
      exact ⟨x,l⟩
    · intro R t
      obtain ⟨x,_,r⟩ := c ∅ R (by infer_instance) t (by simp)
      exact ⟨x,r⟩
  · rintro ⟨d,up,dn,h⟩ L R s t sep
    rcases L.eq_empty_or_nonempty with rfl|l
    · obtain ⟨x,hx⟩ := dn R t
      exact ⟨x,by simp,hx⟩
    rcases R.eq_empty_or_nonempty with rfl|r
    · obtain ⟨x,hx⟩ := up L s
      exact ⟨x,hx,by simp⟩
    refine combine h L R s t l r ?_
    intro a ha
    obtain ⟨x,p,q⟩ := combine (dual_nested h) R {a} t (by infer_instance) r
      (singleton_nonempty _) (by
        intro b hb
        obtain ⟨y,ay,yb⟩ := d _ _ (sep a ha b hb)
        exact ⟨y,yb,by rintro b rfl; exact ay⟩)
    exact ⟨x,q a rfl,p⟩

/-- The singleton passes every inhabited intersection test but fails completeness. -/
theorem singleton_test : (∀ (ι : Type u) (I : ι → Set Unit), (∀ i, (I i).Nonempty) →
    ∃ x, ∀ i, x ∈ I i) ∧ ¬ Complete.{u} Unit := by
  refine ⟨fun _ I h => ⟨(),fun i => ?_⟩,fun c => ?_⟩
  · obtain ⟨⟨⟩,p⟩ := h i
    exact p
  · obtain ⟨⟨⟩,p⟩ := (characterization.mp c).2.1 {()} (by infer_instance)
    exact lt_irrefl _ (p () rfl)

/-- Uniform family on any order with a strictly increasing copy of ℕ. -/
theorem convex_failure (n : ℕ → A) (inc : StrictMono n) :
    let I := fun i => {x | n i < x ∧ ∃ j, x < n j}
    (∀ i, n (i+1) ∈ I i) ∧ Antitone I ∧
    (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ z, x ≤ z → z ≤ y → z ∈ I i) ∧
    ¬ ∃ x, ∀ i, x ∈ I i := by
  refine ⟨fun i => ⟨inc (Nat.lt_succ_self _),i+2,inc (Nat.lt_succ_self _)⟩,
    fun i j ij x hx => ⟨lt_of_le_of_lt (inc.monotone ij) hx.1,hx.2⟩,?_,?_⟩
  · rintro i x hx y ⟨_,j,hj⟩ z xz zy
    exact ⟨lt_of_lt_of_le hx.1 xz,j,lt_of_le_of_lt zy hj⟩
  · rintro ⟨x,hx⟩
    obtain ⟨j,hj⟩ := (hx 0).2
    exact lt_asymm hj (hx j).1
end B107
