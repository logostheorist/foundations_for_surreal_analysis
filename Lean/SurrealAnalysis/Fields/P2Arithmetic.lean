import SurrealAnalysis.Pairs.ProductCut
import SurrealAnalysis.Cuts.BirthdayCuts

/-! Addition and multiplication on arbitrary presentations. No finiteness or
timeliness restriction on the supplied options. The recursion descends only
on canonical options. Uniformity concerns the evaluated outputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Arithmetic
open Dissertation.SurdReview Dissertation.B045.Address Dissertation.B025
open Dissertation.B060 (length length_neg)
variable {x y a b t : Surreal.{u}} {A B : Sides.{u}}

/-- Every earlier lower point is dominated, even when it is not a prefix. -/
theorem earlier_left (p : Presents A x) (l : length a < length x) (h : a < x) :
    ∃ u ∈ A.L, a ≤ u := by
  by_contra! bad
  exact l.not_le (p.2 a ⟨bad,fun _ hr => h.trans (p.1.2 _ hr)⟩)

theorem earlier_right (p : Presents A x) (l : length a < length x) (h : x < a) :
    ∃ u ∈ A.R, u ≤ a := by
  by_contra! bad
  exact l.not_le (p.2 a ⟨fun _ hl => (p.1.1 _ hl).trans h,bad⟩)

def opposite (A : Sides.{u}) : Sides.{u} := ⟨Neg.neg '' A.R, Neg.neg '' A.L⟩

theorem neg_uniform (p : Presents A x) : Presents (opposite A) (-x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact neg_lt_neg (p.1.2 _ hr)
  · rintro _ ⟨l,hl,rfl⟩
    exact neg_lt_neg (p.1.1 _ hl)
  intro t ht
  rw [length_neg,← length_neg t]
  exact p.2 _ ⟨fun l hl => lt_neg.mpr (ht.2 _ ⟨l,hl,rfl⟩),
    fun r hr => neg_lt.mp (ht.1 _ ⟨r,hr,rfl⟩)⟩

/-- To prove least birthday from below, test the earliest point of [t,x]. -/
private theorem lower_test (h : t ≤ x)
    (excluded : ∀ z, t ≤ z → z < x → Minimal z x z → False) : length x ≤ length t := by
  obtain ⟨z,m⟩ := separator h
  rcases m.2.1.eq_or_lt with e|l
  · exact e ▸ m.2.2 t le_rfl h
  exact (excluded z m.1 l ⟨le_rfl,l.le,fun _ a b => m.2.2 _ (m.1.trans a) b⟩).elim

def sum (A B : Sides.{u}) (x y : Surreal.{u}) : Sides.{u} :=
  ⟨(· + y) '' A.L ∪ (x + ·) '' B.L, (· + y) '' A.R ∪ (x + ·) '' B.R⟩

private theorem sum_lower (ha : Presents A x) (hb : Presents B y)
    (h : t ≤ x+y) (l : ∀ a ∈ A.L, a+y < t) (r : ∀ b ∈ B.L, x+b < t) :
    length (x+y) ≤ length t := by
  apply lower_test h
  intro z hz lt m
  rcases below_add lt m with ⟨a,d,e,f⟩ | ⟨b,d,e,f⟩
  · obtain ⟨u,hu,le⟩ := earlier_left ha d e
    exact (l u hu).not_le (hz.trans (f.trans (add_le_add_right le y)))
  · obtain ⟨u,hu,le⟩ := earlier_left hb d e
    exact (r u hu).not_le (hz.trans (f.trans (add_le_add_left le x)))

theorem sum_uniform (ha : Presents A x) (hb : Presents B y) :
    Presents (sum A B x y) (x+y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ (⟨a,h,rfl⟩|⟨b,h,rfl⟩)
    · exact add_lt_add_right (ha.1.1 _ h) y
    · exact add_lt_add_left (hb.1.1 _ h) x
  · rintro _ (⟨a,h,rfl⟩|⟨b,h,rfl⟩)
    · exact add_lt_add_right (ha.1.2 _ h) y
    · exact add_lt_add_left (hb.1.2 _ h) x
  intro t ht
  rcases le_total t (x+y) with h|h
  · exact sum_lower ha hb h (fun a e => ht.1 _ (.inl ⟨a,e,rfl⟩))
      (fun b e => ht.1 _ (.inr ⟨b,e,rfl⟩))
  rw [← length_neg,← length_neg t,neg_add]
  apply sum_lower (neg_uniform ha) (neg_uniform hb) (by rw [← neg_add]; exact neg_le_neg h)
  · rintro _ ⟨a,e,rfl⟩
    rw [← neg_add]
    exact neg_lt_neg (ht.2 _ (.inl ⟨a,e,rfl⟩))
  · rintro _ ⟨b,e,rfl⟩
    rw [← neg_add]
    exact neg_lt_neg (ht.2 _ (.inr ⟨b,e,rfl⟩))

def corner (x y a b : Surreal.{u}) := a*y + x*b - a*b

def product (A B : Sides.{u}) (x y : Surreal.{u}) : Sides.{u} :=
  ⟨{z | ∃ a b, (a ∈ A.L ∧ b ∈ B.L ∨ a ∈ A.R ∧ b ∈ B.R) ∧ corner x y a b = z},
   {z | ∃ a b, (a ∈ A.L ∧ b ∈ B.R ∨ a ∈ A.R ∧ b ∈ B.L) ∧ corner x y a b = z}⟩

theorem difference (x y a b : Surreal.{u}) :
    x*y - corner x y a b = (x-a)*(y-b) := by
  unfold corner
  rw [sub_mul, mul_sub, mul_sub]
  abel

theorem corner_between (ha : Between A x) (hb : Between B y) :
    Between (product A B x y) (x*y) := by
  constructor
  · rintro _ ⟨a,b,h,rfl⟩
    rw [← sub_pos, difference]
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · exact mul_pos (sub_pos.mpr (ha.1 _ l)) (sub_pos.mpr (hb.1 _ r))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ha.2 _ l)) (sub_neg.mpr (hb.2 _ r))
  · rintro _ ⟨a,b,h,rfl⟩
    rw [← sub_neg, difference]
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (ha.1 _ l)) (sub_neg.mpr (hb.2 _ r))
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (ha.2 _ l)) (sub_pos.mpr (hb.1 _ r))

private theorem product_lower (ha : Presents A x) (hb : Presents B y) (h : t ≤ x*y)
    (low : ∀ z ∈ (product A B x y).L, z < t) : length (x*y) ≤ length t := by
  apply lower_test h
  intro z hz lt m
  obtain ⟨a,b,da,db,le,dir⟩ := Dissertation.B047.lower_product lt m
  change z ≤ corner x y a b at le
  rcases dir with ⟨l,r⟩ | ⟨l,r⟩
  · obtain ⟨p,hp,ap⟩ := earlier_left ha da l
    obtain ⟨q,hq,bq⟩ := earlier_left hb db r
    apply (low _ ⟨p,q,.inl ⟨hp,hq⟩,rfl⟩).not_le
    apply (hz.trans le).trans
    rw [← sub_le_sub_iff_left (x*y),difference,difference]
    exact mul_le_mul (sub_le_sub_left ap _) (sub_le_sub_left bq _)
      (sub_nonneg.mpr (hb.1.1 _ hq).le) (sub_nonneg.mpr l.le)
  · obtain ⟨p,hp,pa⟩ := earlier_right ha da l
    obtain ⟨q,hq,qb⟩ := earlier_right hb db r
    apply (low _ ⟨p,q,.inr ⟨hp,hq⟩,rfl⟩).not_le
    apply (hz.trans le).trans
    rw [← sub_le_sub_iff_left (x*y),difference,difference,
      ← neg_mul_neg (x-p) (y-q), ← neg_mul_neg (x-a) (y-b),
      neg_sub,neg_sub,neg_sub,neg_sub]
    exact mul_le_mul (sub_le_sub_right pa _) (sub_le_sub_right qb _)
      (sub_nonneg.mpr (hb.1.2 _ hq).le) (sub_nonneg.mpr l.le)

/-- All four product terms are evaluated using the original input values.
Either side can be empty. No birthday estimate for the product is used. -/
theorem product_uniform (ha : Presents A x) (hb : Presents B y) :
    Presents (product A B x y) (x*y) := by
  refine ⟨corner_between ha.1 hb.1,?_⟩
  intro t ht
  rcases le_total t (x*y) with h|h
  · exact product_lower ha hb h ht.1
  rw [← length_neg,← length_neg t,← neg_mul]
  apply product_lower (neg_uniform ha) hb (by rw [neg_mul]; exact neg_le_neg h)
  rintro _ ⟨a,b,dir,rfl⟩
  have eq (u) : corner (-x) y (-u) b = -corner x y u b := by
    simp only [corner,neg_mul,← neg_add,neg_sub_neg,neg_sub]
  rcases dir with ⟨⟨u,hu,rfl⟩,v⟩|⟨⟨u,hu,rfl⟩,v⟩
  · rw [eq]
    exact neg_lt_neg (ht.2 _ ⟨u,b,.inr ⟨hu,v⟩,rfl⟩)
  · rw [eq]
    exact neg_lt_neg (ht.2 _ ⟨u,b,.inl ⟨hu,v⟩,rfl⟩)

end Dissertation.Phase2.Arithmetic
