import SurrealAnalysis.Embeddings.P2CuestaHereditary

/-! The auxiliary game in Lurie's acceleration argument.
Construct a bound with no right moves and use a left option at twice it. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

theorem anchor (T : Set Game.{u}) [Small.{u} T] :
    ∃ a : PGame.{u}, (0 : Game) ≤ ⟦a⟧ ∧ (∀ x ∈ T, x ≤ (⟦a⟧ : Game)) ∧
      (∀ i, (⟦a.moveLeft i⟧ : Game) ≤ ⟦a⟧) ∧ IsEmpty a.RightMoves := by
  obtain ⟨S,hS,sub,h⟩ := enlarge T
  obtain ⟨a,k⟩ := forms (S := S) S ∅
  have e : IsEmpty a.RightMoves := ⟨fun i =>
    let hi := (k.2 _).2 ⟨i,rfl⟩
    hi.2 hi.1⟩
  have le : ∀ x ∈ S, x ≤ (⟦a⟧ : Game) := fun x hx =>
    (hsets h (fun h _ _ => h) (fun _ _ h => h) (fun _ h => False.elim h) k x hx).2.2 hx
  exact ⟨a,PGame.zero_le_of_isEmpty_rightMoves a,fun _ hx => le _ (sub hx),
    fun i => le _ ((k.1 _).2 ⟨i,rfl⟩).1,e⟩

theorem accelerate (B H : Set Game.{u}) [Small.{u} B] [Small.{u} H]
    (hh : ∀ h ∈ H, ¬ h ≤ 0) :
    ∃ x : Game.{u}, 0 ≤ x ∧ (∀ h ∈ H, ¬ h ≤ x) ∧ (∀ b ∈ B, b ≤ x + x) := by
  obtain ⟨a,az,ha,al,_⟩ := anchor (B ∪ (Neg.neg '' H))
  let A : Game.{u} := ⟦a⟧
  obtain ⟨g,L,R⟩ := realize_sets {A + A} H
  let G : Game.{u} := ⟦g⟧
  have gz : 0 ≤ G := options_le.2 ⟨fun i => isEmptyElim i, fun i => hh _ ((R _).2 ⟨i,rfl⟩)⟩
  have nle : ¬ G ≤ A + A := by
    obtain ⟨i,e⟩ := (L _).1 (Set.mem_singleton _)
    rw [← e]
    exact left_not_ge g i
  have right (i : g.RightMoves) : ¬ (⟦g.moveRight i⟧ : Game) + G ≤ A := by
    intro h
    apply nle
    rw [add_comm] at h
    exact (le_sub_iff_add_le.2 h).trans (by
      rw [sub_eq_add_neg]
      exact add_le_add_left (ha _ (Or.inr ⟨_,(R _).2 ⟨i,rfl⟩,rfl⟩)) A)
  have ag : A ≤ G + G := by
    change (⟦a⟧ : Game) ≤ ⟦g + g⟧
    refine options_le.2 ⟨?_,?_⟩
    · intro i hi
      obtain ⟨j,e⟩ := (L _).1 (Set.mem_singleton _)
      apply left_not_ge (g+g) (PGame.toLeftMovesAdd (.inl j))
      rw [PGame.add_moveLeft_inl]
      change G + G ≤ (⟦g.moveLeft j⟧ : Game) + G
      rw [e]
      exact hi.trans ((al i).trans ((le_add_of_nonneg_right az).trans (le_add_of_nonneg_right gz)))
    · intro i
      apply PGame.rightMoves_add_cases i
      · intro j
        rw [PGame.add_moveRight_inl]
        exact right j
      · intro j
        rw [PGame.add_moveRight_inr]
        change ¬ G + (⟦g.moveRight j⟧ : Game) ≤ A
        rw [add_comm]
        exact right j
  refine ⟨G,gz,?_,fun b hb => (ha b (Or.inl hb)).trans ag⟩
  intro h hH
  obtain ⟨i,rfl⟩ := (R h).1 hH
  exact right_not_le g i

/-- Above every lower constraint, avoiding every forbidden lower bound,
and with no positive multiple below an element of the original group. -/
theorem fast (S D H : Set Game.{u}) [Small.{u} S] (ds : D ⊆ S) (hs : H ⊆ S)
    (sep : ∀ h ∈ H, ∀ d ∈ D, ¬ h ≤ d) :
    ∃ x : Game.{u}, (∀ d ∈ D, d ≤ x) ∧ (∀ h ∈ H, ¬ h ≤ x) ∧
      (∀ n : ℕ, 0 < n → ∀ s ∈ S, ¬ n • x ≤ s) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ s ∈ S, s ≤ n • x) := by
  obtain ⟨T,ht,sub,hT⟩ := enlarge S
  let L := {x : Game.{u} | ∃ d ∈ D, x ≤ d}
  obtain ⟨y,k⟩ := forms (S := T) L ∅
  have down : ∀ {x z}, x ∈ T → x ≤ z → z ∈ L → x ∈ L := by
    rintro _ _ _ h ⟨d,hd,le⟩
    exact ⟨d,hd,h.trans le⟩
  have cmp := hsets hT down (fun _ _ h => h) (fun _ h => False.elim h) k
  let Y := (⟦y⟧ : Game)
  have : Small.{u} H := small_of_injective (Set.inclusion_injective hs)
  let B := Set.range fun p : ℕ × S => p.2.val - p.1 • Y + (1 : Game)
  obtain ⟨x,xz,xh,xb⟩ := accelerate B ((fun z => z - Y) '' H) (by
    rintro _ ⟨h,hh,rfl⟩ le
    obtain ⟨d,hd,k⟩ := (cmp h (sub (hs hh))).2.1 (sub_nonpos.1 le)
    exact sep h hh d hd k)
  have strict (n : ℕ) (hn : 2 ≤ n) (s) (h : s ∈ S) : s < n • (Y+x) := by
    rw [nsmul_add,add_comm]
    apply sub_lt_iff_lt_add.1
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (show (0 : Game) < 1 from PGame.zero_lt_one)) ((xb _ ⟨(n,⟨s,h⟩),rfl⟩).trans (by
      rw [← two_nsmul]
      exact nsmul_le_nsmul_left xz hn))
  have lt (n : ℕ) (hn : 0 < n) (s) (h : s ∈ S) : ¬ n • (Y + x) ≤ s := by
    intro hi
    rw [nsmul_add] at hi
    have le : n • Y ≤ s := (le_add_of_nonneg_right (nsmul_nonneg xz n)).trans hi
    by_cases hn' : n = 1
    · rw [hn',one_nsmul] at le
      exact (cmp s (sub h)).1.1 le
    · exact (strict n (by omega) s h).not_le (by rwa [nsmul_add])
  refine ⟨Y+x,fun d h => ((cmp d (sub (ds h))).2.2 ⟨d,h,le_rfl⟩).trans
    (le_add_of_nonneg_right xz),?_,lt,?_⟩
  · intro h hh k
    rw [add_comm] at k
    exact xh _ ⟨h,hh,rfl⟩ (sub_le_iff_le_add.2 k)
  · exact fun n hn s h => (strict n hn s h).le
end Dissertation.Phase2.Cuesta.Lurie
