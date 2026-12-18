import SurrealAnalysis.Compounds.P2CompoundRules

/-! Addendum 14, ordinary selective play on number forms. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory
open scoped PGame
universe u

/-- Comparing the two sides independently covers empty option sets. -/
def Covers (x y : PGame.{u}) :=
  (∀ i, ∃ j, y.moveLeft i ≤ x.moveLeft j) ∧
  (∀ i, ∃ j, x.moveRight j ≤ y.moveRight i)

theorem covers_equiv {x y : PGame.{u}} (a : Covers x y) (b : Covers y x) :
    x ≈ y := by
  constructor <;> rw [PGame.le_def]
  · exact ⟨fun i => .inl (b.1 i),fun j => .inr (a.2 j)⟩
  · exact ⟨fun i => .inl (a.1 i),fun j => .inr (b.2 j)⟩

theorem numeric_of_covered {x y : PGame.{u}} (n : x.Numeric) (h : Covers x y)
    (l : ∀ i, (y.moveLeft i).Numeric) (r : ∀ j, (y.moveRight j).Numeric) :
    y.Numeric := by
  refine .mk (fun i j => ?_) l r
  obtain ⟨a,ha⟩ := h.1 i
  obtain ⟨b,hb⟩ := h.2 j
  exact ha.trans_lt ((n.left_lt_right a b).trans_le hb)

/-- The induction runs on the actual presentations, so no prior
uniformity assumption is needed for the recursive calls. -/
theorem selective_sum (x y : PGame.{u}) (nx : x.Numeric) (ny : y.Numeric) :
    (sel x y).Numeric ∧ (sel x y ≈ x + y) := by
  induction x using PGame.moveRecOn generalizing y with
  | _ x xl xr =>
    induction y using PGame.moveRecOn with
    | _ y yl yr =>
      have a i := xl i y (nx.moveLeft i) ny
      have b j := yl j (ny.moveLeft j)
      have c i j := xl i (y.moveLeft j) (nx.moveLeft i) (ny.moveLeft j)
      have d i := xr i y (nx.moveRight i) ny
      have e j := yr j (ny.moveRight j)
      have f i j := xr i (y.moveRight j) (nx.moveRight i) (ny.moveRight j)
      rw [selective_eq]
      let z : PGame.{u} := .mk _ _
        (alternatives (fun i => sel (x.moveLeft i) y) (fun j => sel x (y.moveLeft j))
          (fun i j => sel (x.moveLeft i) (y.moveLeft j)))
        (alternatives (fun i => sel (x.moveRight i) y) (fun j => sel x (y.moveRight j))
          (fun i j => sel (x.moveRight i) (y.moveRight j)))
      have cover : Covers (x + y) z := by
        constructor
        · rintro (i|j|⟨i,j⟩)
          · refine ⟨PGame.toLeftMovesAdd (.inl i), ?_⟩
            rw [PGame.add_moveLeft_inl]
            exact (a i).2.1
          · refine ⟨PGame.toLeftMovesAdd (.inr j), ?_⟩
            rw [PGame.add_moveLeft_inr]
            exact (b j).2.1
          · refine ⟨PGame.toLeftMovesAdd (.inl i), ?_⟩
            rw [PGame.add_moveLeft_inl]
            exact (c i j).2.1.trans (add_le_add_left (ny.moveLeft_le j) _)
        · rintro (i|j|⟨i,j⟩)
          · refine ⟨PGame.toRightMovesAdd (.inl i), ?_⟩
            rw [PGame.add_moveRight_inl]
            exact (d i).2.2
          · refine ⟨PGame.toRightMovesAdd (.inr j), ?_⟩
            rw [PGame.add_moveRight_inr]
            exact (e j).2.2
          · refine ⟨PGame.toRightMovesAdd (.inl i), ?_⟩
            rw [PGame.add_moveRight_inl]
            exact (add_le_add_left (ny.le_moveRight j) _).trans (f i j).2.2
      refine ⟨numeric_of_covered (nx.add ny) cover ?_ ?_,covers_equiv ?_ cover⟩
      · rintro (i|j|⟨i,j⟩)
        · exact (a i).1
        · exact (b j).1
        · exact (c i j).1
      · rintro (i|j|⟨i,j⟩)
        · exact (d i).1
        · exact (e j).1
        · exact (f i j).1
      · constructor
        · intro k
          apply PGame.leftMoves_add_cases k
          · intro i
            rw [PGame.add_moveLeft_inl]
            exact ⟨.inl i, (a i).2.2⟩
          · intro j
            rw [PGame.add_moveLeft_inr]
            exact ⟨.inr (.inl j), (b j).2.2⟩
        · intro k
          apply PGame.rightMoves_add_cases k
          · intro i
            rw [PGame.add_moveRight_inl]
            exact ⟨.inl i, (d i).2.1⟩
          · intro j
            rw [PGame.add_moveRight_inr]
            exact ⟨.inr (.inl j), (e j).2.1⟩

theorem selective_uniform {x y x' y' : PGame.{u}} (nx : x.Numeric) (ny : y.Numeric)
    (nx' : x'.Numeric) (ny' : y'.Numeric) (a : x ≈ x') (b : y ≈ y') :
    sel x y ≈ sel x' y' :=
  PGame.Equiv.trans (selective_sum x y nx ny).2
    (PGame.Equiv.trans (PGame.add_congr a b) (PGame.Equiv.symm (selective_sum x' y' nx' ny').2))

theorem selective_value (x y : PGame.{u}) (nx : x.Numeric) (ny : y.Numeric) :
    Surreal.mk (sel x y) (selective_sum x y nx ny).1 = Surreal.mk x nx + Surreal.mk y ny :=
  Quotient.sound (selective_sum x y nx ny).2

end Dissertation.Phase2.Compounds
