import SurrealAnalysis.Embeddings.P2CuestaFrame

/-! The single-pair justification construction for §2.2. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Lurie
open SetTheory Games

namespace Frame

def Fast (U : Frame.{u}) (x : Game.{u}) : Prop :=
  (∀ z, U.F 1 z → -z ≤ x) ∧
  (∀ n : ℕ, 0 < n → ∀ z ∈ U.G, ¬ n • x ≤ z) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ z ∈ U.G, z ≤ n • x)

theorem selectFast (U : Frame.{u}) {n g} (hg : g ∈ U.G) (h : ¬ U.F n g) :
    ∃ x, Fast U x ∧ ∀ z, U.F (n-1) z → ¬ z-g ≤ x := by
  let S := (U.G : Set Game)
  have : Small.{u} S := U.small
  let D := {d | U.F 1 (-d)}
  let H := {a | U.F (n-1) (a+g)}
  have ds : D ⊆ S := fun d hd => by simpa using U.G.neg_mem (U.inside hd)
  have hs : H ⊆ S := fun a ha => by simpa using U.G.sub_mem (U.inside ha) hg
  have sep : ∀ a ∈ H, ∀ d ∈ D, ¬ a ≤ d := by
    intro a ha d hd k
    have i := U.add (show U.F (n-1) (a+g) from ha) (show U.F 1 (-d) from hd)
    rw [sub_add_cancel,add_comm a,add_assoc] at i
    exact h (upward i hg (add_le_of_nonpos_right (by rwa [← sub_eq_add_neg,sub_nonpos])))
  obtain ⟨x,lo,hi,a,b⟩ := fast S D H ds hs sep
  refine ⟨x,⟨fun z hz => lo _ ?_,a,b⟩,fun z hz => hi _ ?_⟩
  · change U.F 1 (- -z)
    simpa
  · change U.F (n-1) (z-g+g)
    simpa

def adjoin (U : Frame.{u}) (x : Game.{u}) (hx : Fast U x)
    (G : AddSubgroup Game.{u}) [Small.{u} G] : Frame.{u} where
  G := G
  small := inferInstance
  F k y := y ∈ G ∧ ∃ i : ℕ, ∃ z, U.F (k+i) z ∧ z+i•x ≤ y
  inside h := h.1
  add := by
    rintro j k y y' ⟨hy,i,z,hz,le⟩ ⟨hy',i',z',hz',le'⟩
    refine ⟨G.add_mem hy hy',i+i',z+z',?_,?_⟩
    · rw [Nat.cast_add,add_add_add_comm]
      exact U.add hz hz'
    · rw [add_nsmul,add_add_add_comm]
      exact add_le_add le le'
  zero := by
    intro y hy
    constructor
    · rintro ⟨_,i,z,hz,le⟩
      rw [zero_add] at hz
      apply le_trans _ le
      match i with
      | 0 =>
        rw [Nat.cast_zero] at hz
        simpa [zero_nsmul] using (U.zero (U.inside hz)).1 hz
      | 1 =>
        rw [Nat.cast_one] at hz
        rw [one_nsmul]
        exact neg_le_iff_add_nonneg'.1 (hx.1 z hz)
      | i+2 =>
        exact neg_le_iff_add_nonneg'.1
          (hx.2.2 _ (by omega) _ (U.G.neg_mem (U.inside hz)))
    · exact fun h => ⟨hy,0,0,by simp [(U.zero U.G.zero_mem).2 le_rfl],by simpa [zero_nsmul]⟩

theorem justify (U : Frame.{u}) {n g} (hg : g ∈ U.G) (h : ¬ U.F n g) :
    ∃ V : Frame.{u}, U ≤ V ∧ V.JustifiedAt n g := by
  obtain ⟨x,hx,avoid⟩ := selectFast U hg h
  obtain ⟨W,hw,mem⟩ := grow U {x}
  have gx : x ∈ W.G := mem (Set.mem_singleton x)
  have : Small.{u} W.G := W.small
  let V := U.adjoin x hx W.G
  have he : U ≤ V := by
    refine ⟨hw.1,?_⟩
    intro j y hy
    constructor
    · rintro ⟨_,i,z,hz,le⟩
      match i with
      | 0 =>
        simp only [Nat.cast_zero,add_zero,zero_nsmul] at hz le
        exact upward hz hy le
      | i+1 =>
        exact False.elim (hx.2.1 _ (Nat.succ_pos i) _ (U.G.sub_mem hy (U.inside hz))
          (le_sub_iff_add_le'.2 le))
    · exact fun f => ⟨hw.1 hy,0,y,by simpa,by simp [zero_nsmul]⟩
  refine ⟨V,he,x,?_,?_⟩
  · exact ⟨gx,1,0,by simpa using (U.zero U.G.zero_mem).2 le_rfl,by simp⟩
  · rintro ⟨_,i,z,hz,le⟩
    match i with
    | 0 =>
      rw [Nat.cast_zero,add_zero] at hz
      rw [zero_nsmul,add_zero,add_comm g] at le
      exact avoid z hz (sub_le_iff_le_add.2 le)
    | i+1 =>
      rw [succ_nsmul,← add_assoc,add_le_add_iff_right] at le
      rw [Nat.cast_add,Nat.cast_one,show n-1+((i:ℤ)+1) = n+i by omega] at hz
      exact h ((agree he _ hg).1 ⟨hw.1 hg,i,z,hz,le⟩)

end Frame

end Dissertation.Phase2.Cuesta.Lurie
