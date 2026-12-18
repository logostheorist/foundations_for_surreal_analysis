import SurrealAnalysis.Pairs.CountBounds
noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B047 Dissertation.B045.Address
open Dissertation.B045.Scale Ordinal Order
open scoped NaturalOps
variable {e d f : Scale.{u}} {x y : Surreal.{u}} {a b : Mark.{u}}

def owner (x : Surreal.{u}) (e : Scale.{u}) : Mark.{u} → Prop
  | .start d => Fresh x e d
  | .term d n => e = d ∧ e ∈ active x ∧ (n = 0 ∨ ¬dyadic (coeff x e))

def offset (e : Scale.{u}) : Mark.{u} → Ordinal.{u}
  | .start d => (w e).rank (w e).marker d.exponent.len
  | .term _ n => phi (power e) + n

theorem owner_active (h : owner x e a) : e ∈ active x := by
  cases a
  · exact h.1
  · exact h.2.1

theorem owner_exists (h : a ∈ keys pref (supp dyadic (coeff x))) :
    ∃ e, owner x e a := by
  cases a with
  | start d =>
    obtain ⟨e,t,v⟩ := h
    exact fresh_iff.mp ⟨e,e.nonzero_iff.mp t,v⟩
  | term d n => exact ⟨d,rfl,d.nonzero_iff.mp h.1,h.2⟩

theorem owner_cross (h : owner x e a) (g : owner x f b) (l : f.val < e.val) :
    prior a b := by
  have r : e.val ≤ (level a).val := by
    cases a
    · exact (down_inside h.2.1).le
    · rw [level,← h.1]
  cases b with
  | term d n =>
    rw [show d = f from g.1.symm]
    exact .inl (l.trans_le r)
  | start d =>
    have t := Fresh.le g (f := e) ⟨owner_active h,l⟩
    rcases (t.trans r).eq_or_lt with u|u
    · exact .inr ⟨Scale.ext_val u.symm,by
        cases a with
        | start j => exact ((t.trans_lt (down_inside h.2.1)).ne u).elim
        | term j n => exact nat_lt_omega0 n⟩
    · exact .inl u

theorem off_lt (h : d ∈ pref e) : offset e (.start d) < phi (power e) := by
  have l := h.2.lt.trans_eq (wlen e).symm
  rw [phi,← Word.rank_count]
  exact Word.rank_strict ((minus_marker l).mp h.2).1 l

theorem owner_order (h : owner x e a) (g : owner x e b) (l : prior a b) :
    offset e a < offset e b := by
  cases a with
  | start d =>
    cases b with
    | start f =>
      have lt : d.exponent.len < f.exponent.len := by
        rcases lt_trichotomy d.exponent.len f.exponent.len with u|u|u
        · exact u
        · have q := h.2.1.1
          rw [u] at q
          have eq := Scale.branch_unique q g.2.1.1
          subst f
          exact (prior.irrefl _ l).elim
        · exact (prior.irrefl _ (l.trans (.inl (nested_down g.2.1 h.2.1 u)))).elim
      exact Word.rank_strict ((minus_marker (h.2.1.2.lt.trans_eq (wlen e).symm)).mp h.2.1.2).1 lt
    | term f n => exact (off_lt h.2.1).trans_le (le_add_right _ _)
  | term d n =>
    cases b with
    | start f =>
      have r : prior (.start f) (.term d n) := .inl (by
        change d.val < f.val; rw [← h.1]; exact down_inside g.2.1)
      exact (prior.irrefl _ (l.trans r)).elim
    | term f m =>
      have lt : (n:Ordinal.{u}) < m := l.resolve_left (by
        simp only [level,← h.1,← g.1,lt_self_iff_false,not_false_eq_true]) |>.2
      exact add_lt_add_left lt _

theorem block_bound (D : Ordinal.{u})
    (cap : ∀ e a, owner x e a → offset e a < D) :
    size x ≤ D * nu x := by
  let s := supportScan x
  let t := scan x
  let P := fun i j => ∃ a ∈ keys pref (supp dyadic (coeff x)), ∃ e,
    owner x e a ∧ t.before a = i ∧ D*s.before e + offset e a = j
  have bound : ∀ e a, owner x e a → D*s.before e + offset e a < D * succ (s.before e) :=
    fun e a h => by rw [Ordinal.mul_succ]; exact add_lt_add_left (cap _ _ h) _
  apply embed P
  · intro i hi
    obtain ⟨a,ha,r⟩ := t.full i hi
    obtain ⟨e,g⟩ := owner_exists ha
    exact ⟨_,(bound e a g).trans_le (mul_le_mul_left'
      (succ_le_of_lt (s.inside _ (owner_active g))) _),a,ha,e,g,r,rfl⟩
  · rintro i j k l ⟨a,ha,e,h,rfl,rfl⟩ ⟨b,hb,f,g,rfl,rfl⟩ lt
    have u := t.ordered _ ha _ hb lt
    rcases lt_trichotomy f.val e.val with q|q|q
    · exact (bound e a h).trans_le ((mul_le_mul_left'
        (succ_le_of_lt (s.step e f (owner_active h) q)) D).trans (le_add_right _ _))
    · rw [Scale.ext_val q] at g ⊢
      exact add_lt_add_left (owner_order h g u) _
    · exact (prior.irrefl _ (u.trans (owner_cross g h q))).elim
end Dissertation.B046
