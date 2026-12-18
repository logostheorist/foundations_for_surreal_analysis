import SurrealAnalysis.Games.P2GameForms

/-! Dominance and bypass on actual game forms. The universal canonical-form
assertion at §2.1 line 168 has a transfinite obstruction, even at ω. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory Ordinal
open scoped PGame
universe u

variable (g : PGame.{u})

def LeftDominated (i j : g.LeftMoves) : Prop :=
  g.moveLeft i ≤ g.moveLeft j

def RightDominated (i j : g.RightMoves) : Prop :=
  g.moveRight j ≤ g.moveRight i

def LeftReversible (i : g.LeftMoves) (r : (g.moveLeft i).RightMoves) : Prop :=
  (g.moveLeft i).moveRight r ≤ g

def RightReversible (i : g.RightMoves) (l : (g.moveRight i).LeftMoves) : Prop :=
  g ≤ (g.moveRight i).moveLeft l

/-- Count distinct option forms, rather than distinct labels for one option. -/
def Reduced : Prop :=
  (∀ i j, LeftDominated g i j → Identical (g.moveLeft i) (g.moveLeft j)) ∧
  (∀ i j, RightDominated g i j → Identical (g.moveRight i) (g.moveRight j)) ∧
  (∀ i r, ¬ LeftReversible g i r) ∧
  (∀ i l, ¬ RightReversible g i l)

def Canonical : Prop := ∀ x, AtOrBelow x g → Reduced x

def PositionClosed : Prop :=
  (∀ i j, ∃ k, Identical ((g.moveLeft i).moveLeft j) (g.moveLeft k)) ∧
  (∀ i j, ∃ k, Identical ((g.moveRight i).moveRight j) (g.moveRight k))

def eraseLeft (i : g.LeftMoves) : PGame.{u} :=
  .mk {j // j ≠ i} g.RightMoves (fun j => g.moveLeft j.val) g.moveRight

def eraseRight (i : g.RightMoves) : PGame.{u} :=
  .mk g.LeftMoves {j // j ≠ i} g.moveLeft (fun j => g.moveRight j.val)

theorem eraseLeft_equiv (i j : g.LeftMoves) (h : j ≠ i) (hd : LeftDominated g i j) :
    eraseLeft g i ≈ g := by
  constructor <;> rw [PGame.le_def]
  · exact ⟨fun k => .inl ⟨k.val, le_rfl⟩, fun k => .inr ⟨k, le_rfl⟩⟩
  · refine ⟨fun k => .inl ?_, fun k => .inr ⟨k, le_rfl⟩⟩
    by_cases hk : k = i
    · subst k
      exact ⟨⟨j, h⟩, hd⟩
    · exact ⟨⟨k,hk⟩, le_rfl⟩

theorem eraseRight_equiv (i j : g.RightMoves) (h : j ≠ i) (hd : RightDominated g i j) :
    eraseRight g i ≈ g := by
  constructor <;> rw [PGame.le_def]
  · refine ⟨fun k => .inl ⟨k, le_rfl⟩, fun k => .inr ?_⟩
    by_cases hk : k = i
    · subst k
      exact ⟨⟨j,h⟩, hd⟩
    · exact ⟨⟨k,hk⟩, le_rfl⟩
  · exact ⟨fun k => .inl ⟨k, le_rfl⟩, fun k => .inr ⟨k.val, le_rfl⟩⟩

def bypassLeft (i : g.LeftMoves) (r : (g.moveLeft i).RightMoves) : PGame.{u} :=
  .mk ({j // j ≠ i} ⊕ ((g.moveLeft i).moveRight r).LeftMoves) g.RightMoves
    (Sum.elim (fun j => g.moveLeft j.val) ((g.moveLeft i).moveRight r).moveLeft)
    g.moveRight

theorem bypassLeft_equiv (i : g.LeftMoves) (r : (g.moveLeft i).RightMoves)
    (h : LeftReversible g i r) : bypassLeft g i r ≈ g := by
  constructor
  · refine PGame.le_of_forall_lf ?_ (fun j => PGame.lf_moveRight (x := bypassLeft g i r) j)
    rintro (j|j)
    · exact PGame.moveLeft_lf j.val
    · exact PGame.moveLeft_lf_of_le h j
  · rw [PGame.le_def]
    refine ⟨fun k => ?_, fun j => .inr ⟨j, le_rfl⟩⟩
    by_cases hk : k = i
    · subst k
      refine .inr ⟨r, PGame.le_of_forall_lf (fun j => ?_) (fun j => ?_)⟩
      · exact PGame.moveLeft_lf (x := bypassLeft g i r) (.inr j)
      · exact PGame.lf_moveRight_of_le h j
    · exact .inl ⟨.inl ⟨k,hk⟩, le_rfl⟩

def bypassRight (i : g.RightMoves) (l : (g.moveRight i).LeftMoves) : PGame.{u} :=
  .mk g.LeftMoves ({j // j ≠ i} ⊕ ((g.moveRight i).moveLeft l).RightMoves)
    g.moveLeft (Sum.elim (fun j => g.moveRight j.val) ((g.moveRight i).moveLeft l).moveRight)

theorem bypassRight_equiv (i : g.RightMoves) (l : (g.moveRight i).LeftMoves)
    (h : RightReversible g i l) : bypassRight g i l ≈ g := by
  constructor
  · rw [PGame.le_def]
    refine ⟨fun j => .inl ⟨j, le_rfl⟩, fun k => ?_⟩
    by_cases hk : k = i
    · subst k
      refine .inl ⟨l, PGame.le_of_forall_lf (fun j => ?_) (fun j => ?_)⟩
      · exact PGame.moveLeft_lf_of_le h j
      · exact PGame.lf_moveRight (x := bypassRight g i l) (.inr j)
    · exact .inr ⟨.inl ⟨k,hk⟩, le_rfl⟩
  · refine PGame.le_of_forall_lf (fun j => PGame.moveLeft_lf (x := bypassRight g i l) j) ?_
    rintro (j|j)
    · exact PGame.lf_moveRight j.val
    · exact PGame.lf_moveRight_of_le h j

/-- Every ordinal below α has no Right moves, so the comparison α ≤ g
forces a Left option of g at least that large. -/
theorem left_cofinal {α β : Ordinal.{u}} (h : α.toPGame ≤ g) (hβ : β < α) :
    ∃ i, β.toPGame ≤ g.moveLeft i := by
  have hl := PGame.lf_of_lf_of_le (toPGame_lf hβ) h
  exact (PGame.lf_iff_exists_le.mp hl).resolve_right fun ⟨i,_⟩ => isEmptyElim i

/-- A non-reversible Left option is bounded by a smaller ordinal. -/
theorem left_bounded {α : Ordinal.{u}} (h : g ≤ α.toPGame)
    (i : g.LeftMoves) (nr : ∀ j, ¬ (g.moveLeft i).moveRight j ≤ α.toPGame) :
    ∃ β < α, g.moveLeft i ≤ β.toPGame := by
  obtain ⟨j,hj⟩ := ((PGame.le_def.mp h).1 i).resolve_right fun ⟨k,hk⟩ => nr k hk
  rw [toPGame_moveLeft'] at hj
  exact ⟨_, toLeftMovesToPGame_symm_lt j, hj⟩

/-- No representative of a nonzero limit ordinal can be reduced at the root.
This also rules out a convention which forbids only strict dominance. -/
theorem limit_obstruction {α : Ordinal.{u}} (ha : IsLimit α) (h : g ≈ α.toPGame) :
    (∃ i r, LeftReversible g i r) ∨ (∃ i j, g.moveLeft i < g.moveLeft j) := by
  obtain ⟨i,_⟩ := left_cofinal g h.2 ha.pos
  by_cases hr : ∃ r, LeftReversible g i r
  · exact .inl ⟨i,hr⟩
  obtain ⟨β,hβ,hi⟩ := left_bounded g h.1 i fun j hj => hr ⟨j,hj.trans h.2⟩
  obtain ⟨j,hj⟩ := left_cofinal g h.2 (ha.succ_lt hβ)
  exact .inr ⟨i,j,hi.trans_lt ((toPGame_lt (Order.lt_succ β)).trans_le hj)⟩

theorem no_canonical_limit {α : Ordinal.{u}} (ha : IsLimit α) (h : g ≈ α.toPGame) :
    ¬ Canonical g := by
  intro c
  obtain ⟨d,_,nr,_⟩ := c g (.inl rfl)
  rcases limit_obstruction g ha h with ⟨i,r,hr⟩ | ⟨i,j,hij⟩
  · exact nr i r hr
  · exact not_le_of_gt hij (d i j hij.le).equiv.2

theorem omega_no_canonical :
    ¬ ∃ g : PGame.{u}, (⟦g⟧ : Game) = omega0.toGame ∧ Canonical g := by
  rintro ⟨g,h,c⟩
  exact no_canonical_limit g isLimit_omega0 (PGame.equiv_iff_game_eq.mpr h) c

theorem omega_partizan : Partizan (omega0.{u}).toPGame := by
  intro h
  obtain ⟨j,_⟩ := (h _ (.inl rfl)).1 (toLeftMovesToPGame ⟨0, omega0_pos⟩)
  exact isEmptyElim j

end Dissertation.Phase2.Games
