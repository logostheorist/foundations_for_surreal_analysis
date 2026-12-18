import SurrealAnalysis.Runs.Reduction

/-! Compare the actual prefixes of the quotient with the reduced
exponent, without postulating a rule for addition of sign words. -/
noncomputable section
universe u
namespace Dissertation.B045
open Ordinal Address
open Dissertation.B060 (length length_neg)
namespace Scale
variable {x t : Surreal.{u}} {e d : Scale.{u}} {i : Ordinal.{u}}

theorem sign_magnitude (ht : t ≠ 0) (a : Dom t e.val) (b : Dom e.val t)
    (h : d.exponent.branch e.exponent i) (hi : i < e.exponent.len) :
    (word d.val).Prefix (word |t|) ∧
      (e.exponent.sym i = 0 ↔ |t| < d.val) ∧
      (e.exponent.sym i = 2 ↔ d.val < |t|) := by
  have p := abs_pos.mpr ht
  have ta : Dom |t| e.val := (Dom.of_le (abs_abs t).le).trans a
  have tb : Dom e.val |t| := b.trans (Dom.of_le (abs_abs t).ge)
  obtain ⟨f,g⟩ := original h hi
  refine ⟨chain_prefix f (e.simplest p ta tb),?_⟩
  rcases lt_trichotomy d.val e.val with l|u|l
  · have v : d.val < |t| := lt_of_not_ge fun k => smaller l
      (tb.trans (Dom.of_le (by rw [abs_of_pos p,abs_of_pos d.pos]; exact k)))
    have r : e.exponent.sym i ≠ 0 := fun c =>
      l.asymm (exponent_compare.mp (Word.minus_lt h c))
    have q : e.exponent.sym i = 2 := by
      unfold Word.sym at r ⊢
      simp only [if_pos hi] at r ⊢
      split_ifs at r ⊢ <;> omega
    exact ⟨iff_of_false r (not_lt.mpr v.le),iff_of_true q v⟩
  · have eq := ext_val u
    subst d
    exact (lt_irrefl _ g).elim
  · have v : |t| < d.val := lt_of_not_ge fun k => smaller l
      ((Dom.of_le (by rw [abs_of_pos p,abs_of_pos d.pos]; exact k)).trans ta)
    have r := Word.lt_branch h (exponent_lt l)
    exact ⟨iff_of_true r v,iff_of_false (by rw [r]; decide) (not_lt.mpr v.le)⟩

/-- Translation by a head is prefix-preserving on the open scale gap
in both directions. This applies to arbitrary real coefficients. -/
theorem translated (p : Surreal.{u}) (a : e.weak.Simple p) (b : d.weak.Simple p)
    (ht : Dom t e.val) :
    (word (p+d.val)).Prefix (word (p+t)) ↔ (word d.val).Prefix (word t) := by
  rcases Dom.total d.val e.val with l|l
  · exact ⟨Ball.reflect a l ht,Ball.translate a l ht⟩
  · exact ⟨Ball.reflect b (Dom.refl _) (ht.trans l),
      Ball.translate b (Dom.refl _) (ht.trans l)⟩

def head (x : Surreal.{u}) (e : Scale.{u}) := e.weak.trunc x

theorem finish (x : Surreal.{u}) (e : Scale.{u}) :
    head x e + term x e = e.strict.trunc x := by unfold head term; abel

theorem signed_prefix (x : Surreal.{u}) (e : Scale.{u}) :
    (word (head x e + term x e)).Prefix (word x) := by
  rw [finish]
  exact e.strict.trunc_prefix _

def orient (t y : Surreal.{u}) := if 0 < t then y else -y

def point (x : Surreal.{u}) (e d : Scale.{u}) :=
  head x e + orient (term x e) d.val

theorem point_inside (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (g : ∀ f, earlier x e f → d.val < f.val) :
    (word (head x e)).Prefix (word (point x e d)) ∧
    (word (point x e d)).Prefix (word (e.strict.trunc x)) := by
  have hp : d.weak.Simple (head x e) := gap_iff.mp g
  have ha : e.weak.Simple (head x e) := e.weak.simple x
  have mt := size_of_term x e
  have a := (sign_magnitude h mt (term_dom h) b hi).1
  rw [← finish]
  unfold point orient
  split
  next ht =>
    rw [abs_of_pos ht] at a
    exact ⟨d.weak.initial hp (by rw [sub_add_cancel_left]; exact d.weak.neg (Dom.refl _)),
      (translated _ ha hp mt).mpr a⟩
  next ht =>
    have l := le_of_not_gt ht
    rw [abs_of_nonpos l] at a
    have tr := (translated _ (e.weak.simple_neg ha) (d.weak.simple_neg hp)
      (e.weak.neg mt)).mpr a
    have ps := reverse_prefix tr
    simp only [neg_add_rev,neg_neg,add_comm] at ps
    refine ⟨d.weak.initial hp ?_,?_⟩
    · rw [sub_add_cancel_left,neg_neg]
      exact Dom.refl _
    · simpa only [add_comm,sub_eq_add_neg] using ps

theorem actual_sign (h : e ∈ active x)
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (g : ∀ f, earlier x e f → d.val < f.val) :
    let j := length (point x e d)
    length (head x e) < j ∧ j < length (e.strict.trunc x) ∧
    (word x).sym j = if 0 < term x e then e.exponent.sym i else 2 - e.exponent.sym i := by
  intro j
  obtain ⟨l,r⟩ := point_inside h b hi g
  obtain ⟨_,neg,pos⟩ := sign_magnitude h (size_of_term x e) (term_dom h) b hi
  have lt : length (head x e) < j := by
    apply lt_of_le_of_ne l.1
    intro eq
    have w := prefix_unique l ⟨le_rfl,fun _ _ => rfl⟩ eq
    unfold point orient at w
    split at w <;> linarith only [d.pos,w]
  have endSign : (word (e.strict.trunc x)).sym j =
      if 0 < term x e then e.exponent.sym i else 2 - e.exponent.sym i := by
    rw [← finish] at r ⊢
    unfold j
    unfold point orient at r ⊢
    have two : e.exponent.sym i = 0 ∨ e.exponent.sym i = 2 := by
      rw [Word.sym,if_pos hi]
      split <;> simp
    split_ifs at r ⊢ with u
    · rw [abs_of_pos u] at neg pos
      rcases two with a|a
      · rw [a]; exact hidden r (add_lt_add_left (neg.mp a) _)
      · rw [a]; exact visible r (add_lt_add_left (pos.mp a) _)
    · rw [abs_of_nonpos (le_of_not_gt u)] at neg pos
      rcases two with a|a
      · rw [a]; exact visible r (add_lt_add_left (by linarith only [neg.mp a]) _)
      · rw [a]; exact hidden r (add_lt_add_left (by linarith only [pos.mp a]) _)
  have lj : j < length (e.strict.trunc x) := by
    apply lt_of_le_of_ne r.1
    intro eq
    change j = length (e.strict.trunc x) at eq
    rw [eq,stop,Word.sym,if_pos hi] at endSign
    split_ifs at endSign <;> contradiction
  have p := e.strict.trunc_prefix x
  refine ⟨lt,lj,?_⟩
  rw [← endSign,Word.sym,Word.sym,if_pos (show j < (word x).len from lj.trans_le p.1),
    if_pos (show j < (word (e.strict.trunc x)).len from lj),p.2 j lj]

end Scale
end Dissertation.B045
