import SurrealAnalysis.NormalForms.Support

/-! Length of a sequence of pairs with no backwards coordinatewise comparison.
No assumption of a product-order maximal extension theorem. -/
noncomputable section
universe u
namespace Dissertation.B047
open Ordinal Dissertation.B045
open scoped NaturalOps


def grid (a b c : Ordinal.{u}) : Prop :=
  ∃ f g : Ordinal.{u} → Ordinal.{u}, (∀ i < c, f i < a ∧ g i < b) ∧
    ∀ i j, i < j → j < c → f i < f j ∨ g i < g j

def positions (c : Ordinal.{u}) : Scan.{u} (· < ·) (Set.Iio c) where
  size := c
  before i := min i c
  bound _ := min_le_right _ _
  mono _ _ h := min_le_min h.le le_rfl
  step i j hi h := by dsimp only; rw [min_eq_left (show i < c from hi).le]; exact lt_min h hi
  inside _ hi := lt_of_le_of_lt (min_le_left _ _) hi
  ordered _ _ _ _ h := lt_of_not_ge fun l => h.not_le (min_le_min l le_rfl)
  full i h := ⟨i,h,min_eq_left h.le⟩

def part (c : Ordinal.{u}) (P : Ordinal.{u} → Prop) : Scan.{u} (· < ·) {i | i < c ∧ P i} :=
  restrictScan (positions c) id (fun _ h => h.1) (fun _ _ => Iff.rfl)

theorem part_grid {a b c : Ordinal.{u}} {P : Ordinal.{u} → Prop} (f g : Ordinal.{u} → Ordinal.{u})
    (bd : ∀ i < c, P i → f i < a ∧ g i < b)
    (ord : ∀ i j, i < j → j < c → P i → P j → f i < f j ∨ g i < g j) :
    grid a b (part c P).size := by
  let t := part c P
  have ex : ∀ i : Ordinal.{u}, ∃ j, i < t.size → j ∈ {i | i < c ∧ P i} ∧ t.before j = i := by
    intro i
    by_cases h : i < t.size
    · obtain ⟨j,hj,e⟩ := t.full i h
      exact ⟨j,fun _ => ⟨hj,e⟩⟩
    exact ⟨0,fun l => (h l).elim⟩
  choose p hp using ex
  refine ⟨f ∘ p,g ∘ p,fun i h => bd _ (hp i h).1.1 (hp i h).1.2,?_⟩
  intro i j l h
  obtain ⟨hi,ei⟩ := hp i (l.trans h)
  obtain ⟨hj,ej⟩ := hp j h
  exact ord _ _ (t.ordered _ hi _ hj (by rw [ei,ej]; exact l)) hj.1 hi.2 hj.2

theorem divide (c : Ordinal.{u}) (P : Ordinal.{u} → Prop) :
    c ≤ (part c P).size ♯ (part c (fun i => ¬ P i)).size := by
  apply (part c P).merge (part c (fun i => ¬ P i)) (positions c)
  intro i hi
  exact (Classical.em (P i)).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩)

theorem grid.swap {a b c : Ordinal.{u}} (h : grid a b c) : grid b a c := by
  obtain ⟨f,g,d,s⟩ := h
  exact ⟨g,f,fun i hi => (d i hi).symm,fun i j l h => (s i j l h).symm⟩

def boundedGrid (a b : Ordinal.{u}) := ∀ c, grid a b c → c ≤ a ⨳ b

theorem boundedGrid.swap {a b : Ordinal.{u}} (h : boundedGrid a b) : boundedGrid b a := by
  intro c t
  rw [nmul_comm]
  exact h c t.swap

theorem joinGrid {a d b : Ordinal.{u}} (ha : boundedGrid a b) (hd : boundedGrid d b) :
    ∀ c, grid (a+d) b c → c ≤ (a ♯ d) ⨳ b := by
  intro c h
  obtain ⟨f,g,bd,ord⟩ := h
  rw [nadd_nmul]
  refine (divide c (fun i => f i < a)).trans (nadd_le_nadd (ha _ ?_) (hd _ ?_))
  · exact part_grid f g (fun i hi p => ⟨p,(bd i hi).2⟩)
      (fun i j l u _ _ => ord i j l u)
  · refine part_grid (fun i => f i - a) g (fun i hi p =>
      ⟨(sub_lt_of_le (le_of_not_gt p)).mpr (bd i hi).1,(bd i hi).2⟩) ?_
    intro i j l u p q
    apply (ord i j l u).imp_left
    intro lt
    apply (add_lt_add_iff_left a).mp
    rw [Ordinal.add_sub_cancel_of_le (le_of_not_gt p),Ordinal.add_sub_cancel_of_le (le_of_not_gt q)]
    exact lt

theorem decompose (a : Ordinal.{u}) : Principal (· ♯ ·) a ∨
    ∃ k < a, ∃ d < a, k + d = a ∧ k ♯ d ≤ a := by
  by_cases hz : a = 0
  · exact .inl (hz.symm ▸ principal_zero)
  let k := omega0 ^ log omega0 a
  have hk : k ≠ 0 := (opow_pos _ omega0_pos).ne'
  have pr : Principal (· ♯ ·) k := principal_natural _
  rcases (opow_log_le_self omega0 hz).eq_or_lt with e|l
  · exact .inl (e ▸ pr)
  have fin : a / k < omega0 := div_opow_log_lt a one_lt_omega0
  have inc : a < k + a := by
    obtain ⟨n,hn⟩ := lt_omega0.mp fin
    have eq : k + a = k * Order.succ (a/k) + a%k := by
      conv => lhs; rhs; rw [← div_add_mod a k]
      have e : Order.succ (a/k) = 1 + a/k := by
        rw [hn,Order.succ_eq_add_one,← Nat.cast_one,← Nat.cast_add,← Nat.cast_add,Nat.add_comm]
      rw [← add_assoc,e,mul_add,mul_one]
    rw [eq]
    exact ((div_lt hk).mp (Order.lt_succ _)).trans_le (le_add_right _ _)
  let d := a - k
  have hd : d < a := (sub_lt_of_le l.le).mpr inc
  have eq : k + d = a := Ordinal.add_sub_cancel_of_le l.le
  refine .inr ⟨k,l,d,hd,eq,(block_bound hk pr k d).trans ?_⟩
  obtain ⟨n,hn⟩ := lt_omega0.mp ((div_le_left hd.le k).trans_lt fin)
  unfold block
  rw [mod_eq_zero_of_dvd (dvd_refl k),zero_nadd,hn,nadd_nat,mul_add,
    div_mul_cancel hk (dvd_refl k),← hn,add_assoc,div_add_mod,eq]

theorem strips {a b p q : Ordinal.{u}} (ha : Principal (· ♯ ·) a)
    (hb : Principal (· ♯ ·) b) (hp : p < a) (hq : q < b) :
    p ⨳ b ♯ a ⨳ q < a ⨳ b := by
  have h := nmul_nadd_lt hp (hb hq hq)
  rw [nmul_nadd,nmul_nadd,← nadd_nmul p p q,← nadd_assoc] at h
  exact (nadd_lt_nadd_iff_right _).mp (h.trans_le
    (nadd_le_nadd_left (nmul_le_nmul_right (ha hp hp).le _) _))

theorem product_bound (a b : Ordinal.{u}) : boundedGrid a b := by
  induction a using Ordinal.induction generalizing b with
  | h a ih =>
    rcases decompose a with ha|⟨k,hk,d,hd,e,l⟩
    · induction b using Ordinal.induction with
      | h b jh =>
        rcases decompose b with hb|⟨k,hk,d,hd,e,l⟩
        · intro c h
          obtain ⟨f,g,bd,ord⟩ := h
          apply le_of_not_gt
          intro lt
          let z := a ⨳ b
          have u := (bd z lt).1
          have v := (bd z lt).2
          have t : z ≤ f z ⨳ b ♯ a ⨳ g z := by
            refine (divide z (fun i => f i < f z)).trans
              (nadd_le_nadd (ih _ u b _ ?_) (jh _ v _ ?_))
            · exact part_grid f g (fun i hi p => ⟨p,(bd i (hi.trans lt)).2⟩)
                (fun i j l r _ _ => ord i j l (r.trans lt))
            · exact part_grid f g (fun i hi p =>
                ⟨(bd i (hi.trans lt)).1,(ord i z hi lt).resolve_left p⟩)
                (fun i j l r _ _ => ord i j l (r.trans lt))
          exact (strips ha hb u v).not_le t
        · apply boundedGrid.swap
          intro c h
          rw [← e] at h
          exact (joinGrid (jh k hk).swap (jh d hd).swap c h).trans (nmul_le_nmul_right l _)
    · intro c h
      rw [← e] at h
      exact (joinGrid (ih k hk b) (ih d hd b) c h).trans (nmul_le_nmul_right l _)

end Dissertation.B047
