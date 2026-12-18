import SurrealAnalysis.Embeddings.P2CuestaFrameUnion

/-! §2.2. A framed game subgroup has a justified hereditary extension. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

namespace Frame

def Next (U V : Frame.{u}) : Prop :=
  U ≤ V ∧ (∃ T : Set Game.{u}, (U.G : Set Game) ⊆ T ∧ T ⊆ V.G ∧ Hereditary T) ∧
  ∀ n g, g ∈ U.G →
    (¬ V.F n g → V.JustifiedAt n g) ∧
    (¬ V.flip.F n g → V.flip.JustifiedAt n g)

theorem step (U : Frame.{u}) : ∃ V, Next U V := by
  have : Small.{u} (U.G : Set Game) := U.small
  obtain ⟨T,ht,incl,hT⟩ := enlarge U.G
  obtain ⟨V,hv,sub⟩ := grow U T
  let Q (p : ℤ × U.G) (W : Frame.{u}) :=
    (¬ W.F p.1 p.2.val → W.JustifiedAt p.1 p.2.val) ∧
    (¬ W.flip.F p.1 p.2.val → W.flip.JustifiedAt p.1 p.2.val)
  have : Small.{u} U.G := U.small
  have extend (n : ℤ) (g : Game.{u}) (W : Frame.{u}) (hg : g ∈ W.G) :
      ∃ B, W ≤ B ∧ (¬ B.F n g → B.JustifiedAt n g) := by
    by_cases h : W.F n g
    · exact ⟨W,le_rfl,fun k => False.elim (k h)⟩
    obtain ⟨B,l,j⟩ := W.justify hg h
    exact ⟨B,l,fun _ => j⟩
  have meet : ∀ p W, V ≤ W → ∃ C, W ≤ C ∧ Q p C := by
    rintro ⟨n,g,hg⟩ W hw
    obtain ⟨B,l,j⟩ := extend n g W (inc (hv.trans hw) hg)
    have gb := inc (hv.trans (hw.trans l)) hg
    obtain ⟨D,m,k⟩ := extend n g B.flip gb
    have md : B ≤ D.flip := by simpa using flip_mono m
    refine ⟨D.flip,l.trans md,?_,?_⟩
    · exact fun h => (j (mt (agree md n gb).2 h)).mono md gb
    · simpa using k
  obtain ⟨W,hw,p⟩ := iterate V Q meet
  refine ⟨W,hv.trans hw,⟨T,incl,fun _ h => inc hw (sub h),hT⟩,?_⟩
  intro n g hg
  obtain ⟨B,l,m,j,k⟩ := p (n,⟨g,hg⟩)
  have gb := inc (hv.trans l) hg
  exact ⟨fun h => (j (mt (agree m n gb).2 h)).mono m gb,
    fun h => (k (mt (agree (flip_mono m) n gb).2 h)).mono (flip_mono m) gb⟩

theorem saturate (U : Frame.{u}) : ∃ V, U ≤ V ∧ V.Justified ∧ Hereditary V.G := by
  choose grow' s using step.{u}
  let f : ℕ → Frame.{u} := Nat.rec U (fun _ V => grow' V)
  have nxt (i : ℕ) : Next (f i) (f (i+1)) := s _
  have mono : Monotone f := monotone_nat_of_le_succ (fun i => (nxt i).1)
  have d : Directed (· ≤ ·) f := fun i j =>
    ⟨max i j,mono (le_max_left _ _),mono (le_max_right _ _)⟩
  obtain ⟨V,le,mem⟩ := unionFrames f d
  refine ⟨V,le 0,?_,?_⟩
  · intro n _ g hg
    obtain ⟨i,hi⟩ := mem _ hg
    obtain ⟨j,k⟩ := (nxt i).2.2 n g hi
    have gb := inc (nxt i).1 hi
    have m := le (i+1)
    exact ⟨fun h => (j (mt (agree m n gb).2 h)).mono m gb,
      fun h => (k (mt (agree (flip_mono m) n gb).2 h)).mono (flip_mono m) gb⟩
  · intro g hg
    obtain ⟨i,hi⟩ := mem _ hg
    obtain ⟨T,h,l,k⟩ := (nxt i).2.1
    obtain ⟨z,e,L,R⟩ := k _ (h hi)
    exact ⟨z,e,fun j => inc (le (i+1)) (l (L j)),fun j => inc (le (i+1)) (l (R j))⟩

end Frame

end Dissertation.Phase2.Cuesta.Lurie
