import SurrealAnalysis.Embeddings.P2CuestaSaturation

/-! §2.2. Lurie's framed realization theorem, proved on actual game values. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

namespace Frame

theorem copies (a : PGame.{u}) (n : ℕ) :
    ∃ z : PGame.{u}, (⟦z⟧ : Game) = (n+1) • (⟦a⟧ : Game) ∧
      ∀ i, ∃ j, (⟦z.moveLeft i⟧ : Game) = ⟦a.moveLeft j⟧ + n • (⟦a⟧ : Game) := by
  induction n with
  | zero =>
    exact ⟨a,by rw [zero_add,one_nsmul],fun i => ⟨i,by rw [zero_nsmul,add_zero]⟩⟩
  | succ n ih =>
    obtain ⟨z,e,h⟩ := ih
    refine ⟨a+z,?_,?_⟩
    · change (⟦a⟧ : Game) + ⟦z⟧ = _
      rw [e,succ_nsmul _ (n+1),add_comm]
    intro i
    apply PGame.leftMoves_add_cases i
    · intro j
      refine ⟨j,?_⟩
      rw [PGame.add_moveLeft_inl]
      exact congrArg ((⟦a.moveLeft j⟧ : Game) + ·) e
    · intro k
      obtain ⟨j,r⟩ := h k
      refine ⟨j,?_⟩
      rw [PGame.add_moveLeft_inr]
      change (⟦a⟧ : Game) + (⟦z.moveLeft k⟧ : Game) = _
      rw [r,succ_nsmul,add_comm,add_assoc]

def Good (U : Frame.{u}) (a : PGame.{u}) : Prop :=
  (∀ g ∈ U.G, ((⟦a⟧ : Game) ≤ g ↔ U.F 1 g) ∧
    (g ≤ (⟦a⟧ : Game) ↔ U.F (-1) (-g))) ∧
  ∀ i, (⟦a.moveLeft i⟧ : Game) ∈ U.G ∧ ¬ U.F 1 (⟦a.moveLeft i⟧ : Game)

theorem good (U : Frame.{u}) (h : Hereditary U.G) :
    ∃ a, U.Good a ∧ U.flip.Good (-a) := by
  let L := {g | U.F (-1) (-g)}
  let R := {g | U.F 1 g}
  have down : ∀ {x y}, x ∈ U.G → x ≤ y → y ∈ L → x ∈ L :=
    fun hx k m => upward m (U.G.neg_mem hx) (neg_le_neg k)
  have up : ∀ {x y}, y ∈ U.G → x ≤ y → x ∈ R → y ∈ R :=
    fun hy k m => upward m hy k
  have sep : ∀ {x y}, x ∈ L → y ∈ R → x ≤ y := by
    intro x y hx hy
    have z := U.add (show U.F 1 y from hy) (show U.F (-1) (-x) from hx)
    rw [add_neg_cancel] at z
    exact sub_nonneg.1 ((U.zero (U.inside z)).1 z)
  have : Small.{u} (U.G : Set Game) := U.small
  obtain ⟨a,k⟩ := forms (S := (U.G : Set Game)) L R
  have c := hsets h down up sep k
  refine ⟨a,⟨c,fun i => (k.1 _).2 ⟨i,rfl⟩⟩,?_,?_⟩
  · intro g hg
    obtain ⟨hi,lo⟩ := c _ (U.G.neg_mem hg)
    change ((-(⟦a⟧ : Game) ≤ g ↔ U.F (-1) g) ∧ (g ≤ -(⟦a⟧ : Game) ↔ U.F (- -1) (-g)))
    rw [neg_neg,neg_le,le_neg]
    simp only [L,Set.mem_setOf_eq,neg_neg] at lo
    exact ⟨lo,hi⟩
  · intro i
    rw [PGame.moveLeft_neg']
    have m := (k.2 _).2 ⟨PGame.toLeftMovesNeg.symm i,rfl⟩
    exact ⟨U.G.neg_mem m.1,m.2⟩

theorem copies_neg (n : ℕ) (x : Game.{u}) : n • -x = -(n • x) := by
  rw [← natCast_zsmul,zsmul_neg,natCast_zsmul]

variable {U : Frame.{u}} {a : PGame.{u}}

theorem reflect (j : U.Justified) (h : U.Good a) (n : ℕ) (g) (hg : g ∈ U.G)
    (le : n • (⟦a⟧ : Game) ≤ g) : U.F n g := by
  induction n generalizing g with
  | zero =>
    rw [zero_nsmul] at le
    rw [Nat.cast_zero]
    exact (U.zero hg).2 le
  | succ n ih =>
    cases n with
    | zero =>
      rw [one_nsmul] at le
      rw [Nat.cast_one]
      exact (h.1 g hg).1.1 le
    | succ n =>
      by_contra hn
      obtain ⟨x,hx,k⟩ := (j _ (by omega) g hg).1 hn
      have gx : -(⟦a⟧ : Game) ≤ x := by
        rw [neg_le]
        exact (h.1 _ (U.G.neg_mem (U.inside hx))).2.2 (by rwa [neg_neg])
      rw [Nat.cast_succ,add_sub_cancel_right] at k
      apply k (ih _ (U.G.add_mem hg (U.inside hx)) _)
      rw [succ_nsmul] at le
      simpa using add_le_add le gx

theorem preserve (j : U.Justified) (s : Hereditary U.G) (ha : U.flip.Good (-a))
    (h : U.Good a) (n : ℕ) (g) (hg : g ∈ U.G)
    (e : U.F n g) : n • (⟦a⟧ : Game) ≤ g := by
  cases n with
  | zero =>
    rw [Nat.cast_zero] at e
    rw [zero_nsmul]
    exact (U.zero hg).1 e
  | succ n =>
    obtain ⟨y,rfl,_,yr⟩ := s _ hg
    obtain ⟨z,eq,m⟩ := copies a n
    rw [← eq]
    refine options_le.2 ⟨?_,?_⟩
    · intro i le
      obtain ⟨k,r⟩ := m i
      rw [r] at le
      obtain ⟨mem,hn⟩ := h.2 k
      have d := reflect j.flip ha n _ (U.G.sub_mem mem hg) (by
        change n • -(⟦a⟧ : Game) ≤ _
        rwa [copies_neg,neg_le_sub_iff_le_add])
      have b := U.add (show U.F (-(n : ℤ)) _ from d) e
      rw [Nat.cast_succ,← add_assoc,neg_add_cancel,zero_add,sub_add_cancel] at b
      exact hn b
    · intro i le
      rw [eq] at le
      have d := reflect j.flip ha (n+1) _ (U.G.neg_mem (yr i)) (by
        change (n+1) • -(⟦a⟧ : Game) ≤ _
        rwa [copies_neg,neg_le_neg_iff])
      have b := U.add e (show U.F (-(↑(n+1 : ℕ) : ℤ)) _ from d)
      rw [add_neg_cancel] at b
      exact right_not_le y i (sub_nonneg.1 ((U.zero (U.inside b)).1 b))

theorem realize (U : Frame.{u}) :
    ∃ x : Game.{u}, ∀ n g, g ∈ U.G → (U.F n g ↔ n • x ≤ g) := by
  obtain ⟨V,le,j,s⟩ := saturate U
  obtain ⟨a,h,ha⟩ := good V s
  refine ⟨⟦a⟧,fun n g hg => ?_⟩
  rw [← agree le n hg]
  have m := inc le hg
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_coe,natCast_zsmul]
    exact ⟨preserve j s ha h n g m,reflect j h n g m⟩
  | negSucc n =>
    have g' : V.flip.flip.Good (- -a) := by simpa using h
    rw [Int.negSucc_coe,neg_zsmul,natCast_zsmul,← copies_neg]
    exact ⟨preserve j.flip s g' ha (n+1) g m,reflect j.flip ha (n+1) g m⟩

end Frame

end Dissertation.Phase2.Cuesta.Lurie
