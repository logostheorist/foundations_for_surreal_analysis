import SurrealAnalysis.Runs.LimitTail

/-! Continuity of the cuts, including limit support. Every day of the
address is covered by exactly one active term. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {d e : Scale.{u}} {i : Ordinal.{u}}

def covers (x : Surreal.{u}) (e : Scale.{u}) (i : Ordinal.{u}) :=
  length (head x e) ≤ i ∧ i < length (e.strict.trunc x)

theorem covers.active (a : covers x e i) : e ∈ Scale.active x :=
  active_iff.mpr fun g => (a.1.trans_lt a.2).ne (congrArg length g.symm)

theorem covers.unique (a : covers x e i) (b : covers x d i) : e = d := by
  rcases lt_trichotomy e.val d.val with l|q|l
  · exact ((not_lt_of_ge ((ordered l x).trans a.1)) b.2).elim
  · exact ext_val q
  · exact ((not_lt_of_ge ((ordered l x).trans b.1)) a.2).elim

theorem next_scale (g : d.strict.trunc x ≠ x) :
    ∃ e ∈ active x, e.val < d.val ∧ head x e = d.strict.trunc x := by
  obtain ⟨e,l,r⟩ := exists_scale (sub_ne_zero.mpr (Ne.symm g))
  have s := d.strict.symm (d.strict.close x)
  have lt : e.val < d.val := lt_of_not_ge fun k => s ((Dom.of_le (by
    rw [abs_of_pos d.pos,abs_of_pos e.pos]; exact k)).trans r)
  have q : head x e = d.strict.trunc x := e.weak.unique
    (fun _ v => d.strict.simple x _ (nest lt _ v)) (e.weak.symm l)
  refine ⟨e,active_iff.mpr ?_,lt,q⟩
  intro u
  have b := e.strict.symm (e.strict.close x)
  change e.strict.trunc x = head x e at u
  rw [u,q] at b
  exact b r

theorem coverage (x : Surreal.{u}) (hi : i < length x) : ∃! e, covers x e i := by
  obtain ⟨y,rfl,g⟩ := day _ hi.le
  have ne : y ≠ x := fun u => hi.ne (congrArg length u)
  obtain ⟨d,a,b⟩ := exists_scale (sub_ne_zero.mpr ne)
  have l : length (head x d) ≤ length y := d.weak.simple x y
    (d.weak.trans a (d.weak.symm (d.weak.close x)))
  by_cases u : length y < length (d.strict.trunc x)
  · have m : covers x d (length y) := ⟨l,u⟩
    exact ⟨d,m,fun _ r => r.unique m⟩
  have w : (word (d.strict.trunc x)).Prefix (word y) :=
    common_prefix (d.strict.trunc_prefix x) g (le_of_not_gt u)
  have p : d.strict.trunc x ≠ x := fun eq => u (hi.trans_eq (congrArg length eq.symm))
  obtain ⟨e,h,lt,eq⟩ := next_scale p
  have h₁ : d.weak.mem (y-head x e) := by
    rw [eq]
    exact d.weak.trans a (d.weak.symm (d.incl _ (d.strict.close x)))
  have h₂ : Dom d.val (y-head x e) := by
    by_contra v
    rw [eq] at v
    exact d.strict.trans v (d.strict.close x) b
  have nz : y-head x e ≠ 0 := by
    intro r
    rw [r] at h₂
    exact d.strict.zero h₂
  have z := d.simplest (abs_pos.mpr nz) ((Dom.of_le (abs_abs _).le).trans h₁)
    (h₂.trans (Dom.of_le (abs_abs _).ge))
  have t := reflect_magnitude (p := head x e) (e.weak.simple x) (e.weak.symm (e.weak.close x))
    (t := x-head x e) (r := y-head x e) (by rw [add_sub_cancel,eq]; exact w)
    (by rw [add_sub_cancel,add_sub_cancel]; exact g) nz
  have v : Dom e.val (x-head x e) := by
    by_contra v
    exact active_iff.mp h (e.strict.unique
      (fun _ k => e.weak.simple x _ (e.incl _ k)) (e.strict.symm v))
  have m := e.weak.symm (e.weak.close x)
  have j := no_foreign (chain_prefix z t) (abs_pos.mpr (show x-head x e ≠ 0 by
    intro f; rw [f] at v; exact e.strict.zero v))
    ((Dom.of_le (abs_abs _).le).trans m) (v.trans (Dom.of_le (abs_abs _).ge))
    (fun k => lt.ne (congrArg val k.symm))
  have q := chain_prefix j.1 (e.simplest (abs_pos.mpr h)
    ((Dom.of_le (abs_abs _).le).trans (size_of_term x e))
    ((term_dom h).trans (Dom.of_le (abs_abs _).ge)))
  have k : length y < length (e.strict.trunc x) := by
    by_contra! r
    have s := common_prefix (e.strict.trunc_prefix x) g r
    rw [← finish,eq] at s
    rw [eq] at h₂
    exact after_smaller h (nest lt _ (size_of_term x e)) q s h₂
  have c : covers x e (length y) := ⟨by rw [eq]; exact w.1,k⟩
  exact ⟨e,c,fun _ r => r.unique c⟩

end Dissertation.B045.Scale
