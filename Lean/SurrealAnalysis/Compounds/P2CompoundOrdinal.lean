import SurrealAnalysis.Compounds.P2CompoundCanonical

/-! Ordinal play on canonical arguments concatenates the sign words. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory Ordinal
open Dissertation.SurdReview Dissertation.B060 Dissertation.B025
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.Phase2.Signs
universe u
variable {x y z t : Surreal.{u}}

private theorem front (x y : Surreal.{u}) (i : Ordinal.{u}) (hi : i < length x) :
    (word (concat x y)).sym i = (word x).sym i := by
  have p := concat_left x y
  simp only [Word.sym, if_pos (hi.trans_le p.1), if_pos (show i < (word x).len from hi), ← p.2 i hi]

private theorem back (x y : Surreal.{u}) (i : Ordinal.{u}) :
    (word (concat x y)).sym (length x + i) = (word y).sym i := by
  by_cases h : i < length y
  · have k : length x + i < length (concat x y) := by
      rw [length_concat]
      exact add_lt_add_left h _
    simp only [Word.sym,if_pos (show _ < (word (concat x y)).len from k),
      if_pos (show _ < (word y).len from h),concat_right _ _ _ h]
  · have k : ¬ length x + i < length (concat x y) := by
      rw [length_concat,add_lt_add_iff_left]
      exact h
    simp only [Word.sym,if_neg (show ¬ _ < (word (concat x y)).len from k),
      if_neg (show ¬ _ < (word y).len from h)]

theorem concat_strict (x : Surreal.{u}) : StrictMono (concat x) := by
  intro a b h
  obtain ⟨i,earlier,diff⟩ := ordered h
  apply Address.compare.mp
  refine ⟨length x + i, ?_, by rw [back,back]; exact diff⟩
  intro j hj
  rcases lt_or_ge j (length x) with l|l
  · rw [front _ _ j l,front _ _ j l]
  · have k := Ordinal.add_sub_cancel_of_le l
    rw [← k,back,back]
    exact earlier _ ((add_lt_add_iff_left _).mp (k.trans_lt hj))

theorem concat_prior (x : Surreal.{u}) (h : Prior z y) :
    Prior (concat x z) (concat x y) := by
  have k : length (concat x z) < length (concat x y) := by
    rw [length_concat,length_concat]
    exact add_lt_add_left (prior_shorter h) _
  apply prior_iff.mpr
  refine ⟨⟨k.le,?_⟩,k⟩
  intro i hi
  rcases lt_or_ge i (length x) with l|l
  · exact ((concat_left x z).2 i l).symm.trans ((concat_left x y).2 i l)
  · have e := Ordinal.add_sub_cancel_of_le l
    have lz : i - length x < length z :=
      (add_lt_add_iff_left _).mp (e.trans_lt (hi.trans_eq (length_concat x z)))
    rw [← e,concat_right _ _ _ lz,concat_right _ _ _ (lz.trans (prior_shorter h))]
    exact h.1.2 _ lz

theorem prior_concat_iff :
    Prior t (concat x y) ↔ Prior t x ∨ ∃ z, Prior z y ∧ concat x z = t := by
  constructor
  · intro h
    rcases lt_or_ge (length t) (length x) with l|l
    · exact .inl (prior_iff.mpr ⟨shorter_of_common h.1 (concat_left _ _) l.le,l⟩)
    · have e := Ordinal.add_sub_cancel_of_le l
      have k : length t - length x < length y := (add_lt_add_iff_left _).mp
        (e.trans_lt ((prior_shorter h).trans_eq (length_concat _ _)))
      let z := restrict y _ k.le
      have hz : Prior z y :=
        prior_iff.mpr ⟨restrict_prefix _ k.le,(length_restrict _ k.le).trans_lt k⟩
      refine .inr ⟨z,hz,prefix_unique (concat_prior x hz).1 h.1 ?_⟩
      rw [length_concat,length_restrict]
      exact e
  · rintro (h|⟨z,h,rfl⟩)
    · exact prior_iff.mpr ⟨extends_trans h.1 (concat_left _ _),
        (prior_shorter h).trans_le (concat_left _ _).1⟩
    · exact concat_prior _ h

theorem canonical_concat_left (x y : Surreal.{u}) :
    (canonical (concat x y)).L = (canonical x).L ∪ concat x '' (canonical y).L := by
  have b := canonical_interval.mpr (concat_left x y)
  ext t
  constructor
  · rintro ⟨hp,ht⟩
    rcases prior_concat_iff.mp hp with h|⟨z,h,rfl⟩
    · exact .inl ⟨h,lt_of_le_of_ne (le_of_not_gt fun w => (b.2 t ⟨h,w⟩).not_le ht.le) h.2⟩
    · exact .inr ⟨z,⟨h,(concat_strict x).lt_iff_lt.mp ht⟩,rfl⟩
  · rintro (h|⟨z,h,rfl⟩)
    · exact ⟨prior_concat_iff.mpr (.inl h.1),b.1 _ h⟩
    · exact ⟨concat_prior x h.1,concat_strict x h.2⟩

theorem canonical_concat_right (x y : Surreal.{u}) :
    (canonical (concat x y)).R = (canonical x).R ∪ concat x '' (canonical y).R := by
  have b := canonical_interval.mpr (concat_left x y)
  ext t
  constructor
  · rintro ⟨hp,ht⟩
    rcases prior_concat_iff.mp hp with h|⟨z,h,rfl⟩
    · exact .inl ⟨h,lt_of_le_of_ne (le_of_not_gt fun w => (b.1 t ⟨h,w⟩).not_le ht.le) h.2.symm⟩
    · exact .inr ⟨z,⟨h,(concat_strict x).lt_iff_lt.mp ht⟩,rfl⟩
  · rintro (h|⟨z,h,rfl⟩)
    · exact ⟨prior_concat_iff.mpr (.inl h.1),b.2 _ h⟩
    · exact ⟨concat_prior x h.1,concat_strict x h.2⟩

private theorem side_union {I J : Type u} {g : PGame.{u}} {f : I → PGame.{u}}
    {k : J → PGame.{u}} {A B : Set Surreal.{u}}
    (a : ExactSide (fun i => SignForm (f i)) A)
    (b : ExactSide (fun j => SignForm (k j)) B)
    (ih : ∀ j {z}, SignForm (k j) z → SignForm (compound .ordinal g (k j)) (concat x z)) :
    ExactSide (fun i => SignForm (Sum.elim f (fun j => compound .ordinal g (k j)) i))
      (A ∪ concat x '' B) := by
  constructor
  · rintro (i|j)
    · obtain ⟨w,hw,e⟩ := a.1 i
      exact ⟨w,.inl hw,e⟩
    · obtain ⟨w,hw,e⟩ := b.1 j
      exact ⟨_,.inr ⟨w,hw,rfl⟩,ih j e⟩
  · rintro t (ht|⟨w,hw,rfl⟩)
    · obtain ⟨i,h⟩ := a.2 _ ht
      exact ⟨.inl i,h⟩
    · obtain ⟨j,h⟩ := b.2 _ hw
      exact ⟨.inr j,ih j h⟩

theorem ordinal_signForm {g h : PGame.{u}} (hg : SignForm g x) (hh : SignForm h y) :
    SignForm (compound .ordinal g h) (concat x y) := by
  obtain ⟨a,b⟩ := (signForm_iff _ _).mp hg
  induction h using PGame.moveRecOn generalizing y with
  | _ h l r =>
    obtain ⟨c,d⟩ := (signForm_iff _ _).mp hh
    rw [ordinal_eq,signForm_iff,canonical_concat_left,canonical_concat_right]
    exact ⟨side_union a c (fun i _ hi => l i hi),side_union b d (fun j _ hj => r j hj)⟩

theorem ordinal_value {g h : PGame.{u}} (hg : SignForm g x) (hh : SignForm h y) :
    ∃ n : (compound .ordinal g h).Numeric, Surreal.mk _ n = concat x y ∧
      (compound .ordinal g h).birthday = length x + length y := by
  simpa only [length_concat] using signForm_correct (ordinal_signForm hg hh)

theorem concat_epsilon {T : Ordinal.{u}} (e : omega0 ^ T = T)
    (a : length x < T) (b : length y < T) : length (concat x y) < T := by
  rw [length_concat]
  exact (add_le_nadd (a := length x) (b := length y)).trans_lt (nadd_lt_omega_fixed e a b)

end Dissertation.Phase2.Compounds
