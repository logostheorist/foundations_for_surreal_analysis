import SurrealAnalysis.Pairs.FiniteClosure
import SurrealAnalysis.Pairs.BinaryCount

noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Dyadic
open Dissertation.B045.Scale Ordinal Order
open Dissertation.B060 (length length_zero length_add_le)
open scoped NaturalOps

theorem phi_constant {x : Surreal.{u}} (p : 0 < x) (h : constant x 2) : phi x = 1 := by
  apply h.le_one.antisymm
  have u : 0 < length x := by
    apply lt_of_le_of_ne (Ordinal.zero_le _)
    intro eq
    have v := min_prefix (.inl (show Minimal 0 x 0 from
      ⟨le_rfl,p.le,fun _ _ _ => by rw [length_zero];exact Ordinal.zero_le _⟩))
    exact p.ne (prefix_unique v ⟨le_rfl,fun _ _ => rfl⟩ (length_zero.trans eq))
  have t : (word x).marker 0 := by
    refine ⟨fun _ l => ((Ordinal.zero_le _).not_lt l).elim,.inr ?_⟩
    intro j _ l
    have a := h j l
    rw [Word.sym,if_pos l] at a
    split at a <;> simp_all
  rw [phi,← Word.rank_count]
  exact one_le_iff_pos.mpr ((Ordinal.zero_le _).trans_lt (Word.rank_strict t u))

theorem nat_word (n : ℕ) : length (n:Surreal.{u}) = n ∧ constant (n:Surreal.{u}) 2 := by
  induction n with
  | zero => simp [constant,length_zero]
  | succ n ih =>
    have l : (n:Surreal.{u}) < n+1 := lt_add_one _
    have aux : ∀ t : Surreal.{u}, n < t → length (n:Surreal.{u}) < length t := by
      intro t lt
      obtain ⟨i,_,a⟩ := ordered lt
      have k : length (n:Surreal.{u}) ≤ i := by
        by_contra! g
        rw [ih.2 _ g,Word.sym] at a
        split_ifs at a <;> omega
      by_contra! g
      rw [symbol,symbol,if_neg (not_lt.mpr k),if_neg (not_lt.mpr (g.trans k))] at a
      exact a.false
    have p := min_prefix (.inl (show Minimal n (n+1) (n:Surreal.{u}) from
      ⟨le_rfl,l.le,fun t a _ => a.eq_or_lt.elim (fun h => (congrArg length h).le)
        (fun h => (aux t h).le)⟩))
    have b := length_add_le (n:Surreal.{u}) 1
    rw [one_length,nadd_one] at b
    have q := (succ_le_of_lt (aux _ l)).antisymm b
    rw [Nat.cast_succ,Nat.cast_succ]
    refine ⟨by rw [← q,ih.1,Ordinal.add_one_eq_succ],?_⟩
    intro i hi
    rw [← q,lt_succ_iff] at hi
    rcases hi.eq_or_lt with rfl|r
    · exact visible p l
    have a := ih.2 i r
    rw [Word.sym,if_pos (show i < (word (n:Surreal.{u})).len from r),p.2 i r] at a
    rwa [Word.sym,if_pos (r.trans_le p.1)]

def alt : ℕ → List Bool
  | 0 => []
  | n+1 => true::false::alt n

def zeros : ℕ → List Bool
  | 0 => []
  | n+1 => false::false::zeros n

def numerator : ℕ → ℕ
  | 0 => 1
  | n+1 => 4^(n+1) + numerator n

theorem value_count (w : List Bool) : phi (value.{u} w) = pairs w :=
  (agrees.{u} ⟨_,w,rfl⟩).trans (congrArg Nat.cast (compute w))

theorem zero_shift (n : ℕ) : (4:Surreal.{u})^n * value (zeros n) = value [] := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    have q : (4:Surreal.{u}) * value (zeros (n+1)) = value (zeros n) := by
      have a := step.{u} false (false::zeros n)
      have b := step.{u} false (zeros n)
      simp only [Bool.false_eq_true,↓reduceIte,zero_add] at a b
      rw [zeros];linarith
    rw [pow_succ,mul_assoc,q,ih]

theorem product_value (n : ℕ) :
    (numerator n : Surreal.{u}) * value (zeros n) = value (alt n) := by
  induction n with
  | zero => simp [numerator,zeros,alt]
  | succ n ih =>
    have a := step.{u} true (false::alt n)
    have b := step.{u} false (alt n)
    have c := step.{u} false (false::zeros n)
    have d := step.{u} false (zeros n)
    simp only [Bool.false_eq_true,↓reduceIte,zero_add] at a b c d
    have m : (4:Surreal.{u}) * value (zeros (n+1)) = value (zeros n) := by
      rw [zeros]; linarith
    have v := congrArg (fun x : Surreal.{u} => (numerator n:Surreal.{u})*x) m
    dsimp at v
    rw [ih] at v
    rw [numerator,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul,zero_shift,alt]
    linarith [start.{u}]

theorem witnesses (n : ℕ) :
    phi (numerator n : Surreal.{u}) = 1 ∧ phi (value.{u} (zeros n)) = 1 ∧
    phi ((numerator n : Surreal.{u}) * value (zeros n)) = (n:Ordinal.{u})+1 := by
  have p : 0 < numerator n := by cases n <;> simp [numerator]
  have a : rises false (alt n) = n := by
    clear p
    induction n with
    | zero => rfl
    | succ n ih => simp [alt,rises,ih,Nat.add_comm]
  have b : rises false (zeros n) = 0 := by
    clear p a
    induction n with
    | zero => rfl
    | succ n ih => simp [zeros,rises,ih]
  rw [product_value,value_count,value_count,pairs,pairs,a,b,Nat.add_comm 1 n]
  simpa using phi_constant (by exact_mod_cast p : (0:Surreal.{u}) < numerator n) (nat_word (numerator n)).2

theorem sharp : IsLUB {i : Ordinal.{u} | ∃ x y : Surreal.{u},
    phi x = 1 ∧ phi y = 1 ∧ phi (x*y) = i} omega0 := by
  constructor
  · rintro _ ⟨x,y,h,g,rfl⟩
    exact (finiteClosure (h.trans_lt one_lt_omega0) (g.trans_lt one_lt_omega0)).le
  intro k hk
  by_contra! lt
  obtain ⟨n,rfl⟩ := lt_omega0.mp lt
  obtain ⟨a,b,t⟩ := witnesses.{u} n
  exact (lt_add_one (n:Ordinal.{u})).not_le (hk ⟨_,_,a,b,t⟩)
end Dissertation.B046
