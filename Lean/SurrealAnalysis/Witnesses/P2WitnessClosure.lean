import SurrealAnalysis.Witnesses.P2WitnessClub

/-! The all-formula profile enlarged by the actual operation values
in one structure. Every point in the club supplies both closure under
all named operations and an elementary induced substructure. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness Dissertation.B060
variable (L : Language.{v,w}) {B : Type*} [L.Structure B] (b : B → Ordinal.{u})
    {U T t : Ordinal.{u}}

def opEntries (t : Ordinal.{u}) : Set Ordinal.{u} :=
  {a | ∃ (n : ℕ) (f : L.Functions n) (x : Fin n → B), tuple b x < t ∧
    a = Order.succ (b (Structure.funMap f x))}

def enlarged (t : Ordinal.{u}) :=
  sSup (entries b (Set.univ : Set (Matrix L)) t ∪ opEntries L b t)

variable {L b}

theorem Ceiling.enlarged_bound (c : Ceiling b U) :
    U ∈ upperBounds (entries b (Set.univ : Set (Matrix L)) t ∪ opEntries L b t) := by
  rintro a (p|⟨_,_,_,_,rfl⟩)
  · exact c.upper p
  exact Order.succ_le_iff.mpr (c.2 _)

theorem enlarged_iff (c : Ceiling b U) :
    enlarged L b t ≤ T ↔
    profile b (Set.univ : Set (Matrix L)) t ≤ T ∧
    ∀ n (f : L.Functions n) (x : Fin n → B), tuple b x < t → b (Structure.funMap f x) < T := by
  constructor
  · intro p
    refine ⟨(csSup_le' fun _ h => le_csSup ⟨U,c.enlarged_bound⟩ (Or.inl h)).trans p,?_⟩
    intro n f x h
    exact Order.succ_le_iff.mp ((le_csSup ⟨U,c.enlarged_bound⟩
      (Or.inr ⟨n,f,x,h,rfl⟩)).trans p)
  · rintro ⟨q,r⟩
    apply csSup_le'
    rintro _ (h|⟨n,f,x,h,rfl⟩)
    · exact (le_csSup ⟨U,c.upper⟩ h).trans q
    exact Order.succ_le_iff.mpr (r n f x h)

theorem enlarged_mono (c : Ceiling b U) : Monotone (enlarged L b) := by
  intro s t l
  have p := (enlarged_iff (t := t) (L := L) c).mp le_rfl
  exact (enlarged_iff c).mpr ⟨(profile_mono c _ l).trans p.1,
    fun n f x h => p.2 n f x (h.trans_le l)⟩

def ElementaryAt (L : Language.{v,w}) {B : Type*} [L.Structure B]
    (b : B → Ordinal.{u}) (T : Ordinal.{u}) :=
  ∃ cl : ClosedAt L b T, Elementary (induced cl).subtype

theorem elementary_point (c : Ceiling b U) (h : T ∈ points U (enlarged L b)) :
    ElementaryAt L b T := by
  have l := h.2.1
  have cl : ClosedAt L b T := by
    intro n f x hx
    have a := l.succ_lt ((tuple_lt l.pos).mpr hx)
    exact ((enlarged_iff c).mp (h.2.2 _ a)).2 n f x (Order.lt_succ _)
  refine ⟨cl,(singles_and_tuples c l.pos (induced_whole cl)).2.mpr ?_⟩
  exact (profile_limit c l).mpr fun t p => ((enlarged_iff c).mp (h.2.2 t p)).1

theorem elementary_club (c : Ceiling b U) (cf : Cardinal.aleph0 < U.cof)
    (localBound : ∀ t < U, enlarged L b t < U) :
    ∃ C, Club U C ∧ ∀ T ∈ C, ElementaryAt L b T :=
  ⟨_,closure_points cf (enlarged_mono c) localBound,fun _ h => elementary_point c h⟩

theorem tree_club [L.Structure (Tree U)] (cf : Cardinal.aleph0 < U.cof)
    (localBound : ∀ t < U, enlarged L (@birthday U) t < U) :
    ∃ C, Club U C ∧ ∀ T ∈ C, ElementaryAt L (@birthday U) T :=
  elementary_club (tree_ceiling (Ordinal.aleph0_le_cof.mp cf.le).pos) cf localBound

theorem veblen_club (c : Ceiling b U) (cf : Cardinal.aleph0 < U.cof)
    (localBound : ∀ t < U, enlarged L b t < U) (m : Ordinal.{u})
    (g : ∀ t < U, phi (m+1) t < U) :
    ∃ C, Club U C ∧ ∀ T ∈ C, ElementaryAt L b T ∧ phi (m+1) T = T := by
  obtain ⟨C,k,h⟩ := normal_points cf (enlarged_mono c) localBound (phi_normal _) g
  exact ⟨C,k,fun T r => ⟨elementary_point c (h T r).1,(h T r).2⟩⟩

end Dissertation.Phase2.Witness
