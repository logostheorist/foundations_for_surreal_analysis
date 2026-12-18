import SurrealAnalysis.Runs.SignExpansion

/-! A whole monochromatic term must have a dyadic coefficient. Two
successive such terms give the strict descent required by RunJoin. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {x : Surreal.{u}} {e d : Scale.{u}} {i : Ordinal.{u}}

def monochrome (x : Surreal.{u}) (e : Scale.{u}) :=
  ∀ i, covers x e i → (word x).sym i = (word x).sym (length (head x e))

theorem mono_dyadic (h : e ∈ active x) (m : monochrome x e) :
    dyadic (coeff x e) := by
  by_contra c
  obtain ⟨a,b,_,_,p,q,l,r,u,v⟩ := nondyadic_tail h c (grows h)
  have s := e.strict.trunc_prefix x
  have ra := visible (chain_prefix p s) (prefix_lt p s l)
  have rb := hidden (chain_prefix q s) (prefix_gt q s r)
  have lt : length a < length (e.strict.trunc x) := lt_of_le_of_ne p.1
    (fun eq => l.ne (prefix_unique p ⟨le_rfl,fun _ _ => rfl⟩ eq))
  have gt : length b < length (e.strict.trunc x) := lt_of_le_of_ne q.1
    (fun eq => r.ne.symm (prefix_unique q ⟨le_rfl,fun _ _ => rfl⟩ eq))
  rw [m _ ⟨u.le,lt⟩] at ra
  rw [m _ ⟨v.le,gt⟩,ra] at rb
  contradiction

theorem mono_deletes (h : e ∈ active x) (m : monochrome x e)
    (s : e.exponent.sym i = 0) : ¬keepSign x e i := by
  intro k
  have l : i < e.exponent.len := by
    by_contra u
    rw [Word.sym,if_neg u] at s
    contradiction
  obtain ⟨d,b,_⟩ := e.has_branch l
  obtain ⟨y,a⟩ := (survives_iff h b l).mp k
  obtain ⟨u,v,r⟩ := sign_of_scale h b l a
  rw [m _ ⟨u.le,v⟩,(starts h).2,signAt,s] at r
  split at r <;> contradiction

theorem mono_step (h : e ∈ active x) (p : previous x e d)
    (a : monochrome x d) (b : monochrome x e) :
    Word.MonoStep e.exponent d.exponent := by
  refine ⟨exponent_lt p.1.2,?_⟩
  intro i s
  have k := mono_deletes h b s
  have v : shared x e i := by
    by_contra u
    apply k
    refine fun _ => ⟨u,?_⟩
    rintro ⟨f,q,c,_⟩
    have t := ext_val ((q.2 _ p.1).antisymm (p.2 _ q.1))
    subst f
    exact c (mono_dyadic p.1.1 a)
  obtain ⟨f,t,g⟩ := v
  exact ⟨f.exponent,fun r => (not_lt_of_ge (p.2 _ t)) (exponent_compare.mp r),g⟩

theorem no_mono_chain (x : Surreal.{u}) (f : ℕ → Scale.{u})
    (h : ∀ n, previous x (f (n+1)) (f n)) (m : ∀ n, monochrome x (f n)) : False :=
  no_infinite_descent (fun n => (f n).exponent.len) fun n =>
    (mono_step (h (n+1)).1.1 (h n) (m n) (m (n+1))).shorter

end Dissertation.B045.Scale
