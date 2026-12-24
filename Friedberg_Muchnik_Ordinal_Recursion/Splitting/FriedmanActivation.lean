module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanPropagation

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u
variable {J T : Obj height.{u} → Obj height → Prop}
  {E : Bool → Obj height.{u} → Obj height → Prop}
  {D A H P N n Δ r τ W B U : Obj height.{u}}

def Reserved (Δ n r τ W : Obj height.{u}) :=
  ∀ v t, RowAt W v t → (Mem v Δ → Mem t n) ∧ (v = r → Mem t τ)

def SearchArm (E : Obj height.{u} → Obj height → Prop)
    (D A H P N n Δ r τ U : Obj height.{u}) :=
  ∃ W U' Q z, Mem W (candidates D A H P N) ∧ Mem U' (alphabet N) ∧
    Mem Q (alphabet N) ∧ Mem z N ∧ Included U U' ∧ Output E U' Q z ∧
      Included Q W ∧ Reserved Δ n r τ W

def Search (T : Obj height.{u} → Obj height → Prop)
    (E : Bool → Obj height → Obj height → Prop) (D A H P N n Δ r τ : Obj height) :=
  ∃ U : Bool → Obj height, ∃ z, Mem z N ∧ Output T (wholeRow r) (Eval.pair (U false) (U true)) z ∧
    (∀ i, Mem (U i) (alphabet N)) ∧ ∀ i, SearchArm (E i) D A H P N n Δ r τ (U i)

/-- On rows at or above the origin already exposed, a direct prohibition
outside the earlier ones can hit only the chosen row at or above τ,
or a row predicting the new flag at or above n. -/
def Protection (J : Obj height.{u} → Obj height → Prop) (A P N n Δ r τ : Obj height) :=
  ∀ i B, J i B → ∀ v t, Mem v N → ¬ Mem v A → ¬ RowAt P v t → RowAt B v t →
    (v = r ∧ ¬ Mem t τ) ∨ (Mem v Δ ∧ ¬ Mem t n)

theorem protected_word (s : DecisionStages J)
    (h : Exact (fun z => ¬ Forbidden D J z) (block A) H) (d : Cut alpha N)
    (p : Protection J A P N n Δ r τ) (m : Mem W (candidates D A H P N))
    (w : Reserved Δ n r τ W) : Success (Forbidden D J) W := by
  obtain ⟨mw, c, a⟩ := mem_candidates.mp m
  have sub := (mem_words_iff (block_small d)).mp mw
  have clear : Clear J W := by
    intro i B b z mz y
    obtain ⟨v, t, rfl, mv, mt⟩ := productObj_iff.mp (sub _ mz)
    obtain ⟨no, low⟩ := a _ mz
    by_cases l : Mem v A
    · have good := ((h _).mp (low (productObj_iff.mpr ⟨_, _, rfl, l, mt⟩))).2
      exact good ((propagated_prohibition D s).sound _ _ b _ y)
    · rcases p _ _ b _ _ mv l no y with ⟨e,g⟩|⟨e,g⟩
      · exact g ((w v t mz).2 e)
      · exact g ((w v t mz).1 e)
  exact ⟨⟨_, d, sub⟩, fun _ m no => no.2 ⟨W, m, c, clear⟩⟩

theorem activation_impossible (s : DecisionStages J)
    (h : Exact (fun z => ¬ Forbidden D J z) (block A) H)
    (t : Sound (Forbidden D J) (Claim T) E) (d : Cut alpha N)
    (cr : Cut alpha r) (ct : Cut omegaOne τ)
    (p : Protection J A P N n Δ r τ) (m : Search T E D A H P N n Δ r τ)
    (j : ∃ i B, J i B ∧ RowAt B r τ) : False := by
  obtain ⟨U, z, cz, o, u, arm⟩ := m
  obtain ⟨i, B, b, hit⟩ := j
  have a : ∀ i, Valid (U i) ∧ ∃ U' Q z, Included (U i) U' ∧ Cut alpha z ∧
      Output (E i) U' Q z ∧ Success (Forbidden D J) Q := by
    intro i
    obtain ⟨W, U', Q, y, mw, _, _, my, a, g, q, v⟩ := arm i
    exact ⟨⟨N, d, (mem_words_iff (block_small d)).mp (u i)⟩, U', Q, y, a, d.of_mem my, g,
      (protected_word s h d p mw v).subset q⟩
  have ok := t _ (valid_row cr) U ⟨z, d.of_mem cz, o⟩ a
  exact ok.2 _ (mem_tagSupport.mpr ⟨τ, ct, rfl⟩)
    ((propagated_prohibition D s).sound i B b _ hit)

def Skipped (T : Obj height.{u} → Obj height → Prop)
    (E : Bool → Obj height → Obj height → Prop) (D A H B N n r : Obj height) :=
  ∃ P Δ, Included P B ∧ (∀ v, Mem v Δ → ∀ t, Mem t time → ¬ Mem t n → RowAt B v t) ∧
    ∀ τ, Mem τ time → ¬ Mem τ n → ¬ Search T E D A H P N n Δ r τ

theorem reserve_of_limited {R : Obj height.{u} → Obj height → Prop}
    (d : Cut alpha N) (p : Included P B)
    (b : ∀ v, Mem v Δ → ∀ t, Mem t time → ¬ Mem t n → RowAt B v t)
    (m : Avoidance R N (candidates D A H B N) r U) :
    ∃ t, Mem t time ∧ ∀ τ, Included t τ → SearchArm R D A H P N n Δ r τ U := by
  obtain ⟨W, U', Q, z, w, u, q, y, i, o, g, t, mt, l⟩ := m
  obtain ⟨mw, c, a⟩ := mem_candidates.mp w
  have e : Mem W (candidates D A H P N) := mem_candidates.mpr ⟨mw, c,
    fun x m => ⟨fun z => (a _ m).1 (p x z), (a _ m).2⟩⟩
  refine ⟨t, mt, fun τ le => ⟨W, U', Q, z, e, u, q, y, i, o, g, ?_⟩⟩
  intro v s row
  obtain ⟨v', s', eq, _, ms⟩ := productObj_iff.mp ((mem_words_iff (block_small d)).mp mw _ row)
  obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp eq
  refine ⟨fun k => Classical.byContradiction fun no => (a _ row).1 (b v k s ms no), ?_⟩
  rintro rfl
  exact le _ (l s ms row)

theorem Skipped.excludes (s : Skipped T E D A H B N n r) (d : Cut alpha N) (cn : Mem n time)
    {Z : Bool → Obj height.{u}} (m : ∀ i, Mem (Z i) (alphabet N)) {z}
    (cz : Mem z N) (o : Output T (wholeRow r) (Eval.pair (Z false) (Z true)) z) :
    ¬ ∀ i, Avoidance (E i) N (candidates D A H B N) r (Z i) := by
  intro all
  obtain ⟨P, Δ, sub, b, no⟩ := s
  choose t c w using fun i => reserve_of_limited d sub b (all i)
  have read (x) (q : Mem x time) := mem_toZFSet_iff.mp (show x.val ∈ omegaOne.toZFSet from q)
  obtain ⟨j, hj, e⟩ := read n cn
  choose k l a using fun i => read _ (c i)
  have lt := max_lt hj (max_lt (l false) (l true))
  have ge : ¬ Mem (idx lt) n := by
    rw [Mem, ← e]
    exact toZFSet_mem_toZFSet_iff.not.mpr (le_max_left _ _).not_gt
  refine no (idx lt) ((cut_point limit _).mpr lt) ge ⟨Z, z, cz, o, m, ?_⟩
  intro i
  apply w i
  intro x mx
  rw [Mem, ← a i] at mx
  have small : k i ≤ max (k false) (k true) := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact toZFSet_subset_toZFSet_iff.mpr (small.trans (le_max_right _ _)) mx

def Activated (T : Obj height.{u} → Obj height → Prop)
    (E : Bool → Obj height → Obj height → Prop) (D A H : Obj height)
    (J : Obj height → Obj height → Prop) :=
  ∃ N P n Δ r τ, Cut alpha N ∧ Cut alpha r ∧ Cut omegaOne τ ∧
    Protection J A P N n Δ r τ ∧ Search T E D A H P N n Δ r τ ∧
    ∃ i B, J i B ∧ RowAt B r τ

def Probes (T : Obj height.{u} → Obj height → Prop)
    (E : Bool → Obj height → Obj height → Prop) (D A H : Obj height)
    (J : Obj height → Obj height → Prop) :=
  ∀ M, Cut alpha M → ∃ r, Included M r ∧ Cut alpha r ∧
    Correct (Forbidden D J) D r ∧ Clear J (wholeRow r) ∧
    ∀ n, ∀ h : n < omegaOne, Mem r (segment h) →
      ∀ B, J (idx h) B → Skipped T E D A H B (segment h) (idx h) r

/-- At an accurately predicted origin, either there is a protected
activation, or cofinally many accurate probes pass through every visit
without a direct prohibition. -/
def OriginRule (D : Obj height.{u}) (J : Obj height → Obj height → Prop) :=
  ∀ T E, Native2 Mem T → (∀ i, Native2 Mem (E i)) →
    ∃ A H, Cut alpha A ∧ Exact (fun z => ¬ Forbidden D J z) (block A) H ∧
      (Activated T E D A H J ∨ Probes T E D A H J)

theorem simultaneous_of_origins (s : DecisionStages J) (u : OriginRule D J) :
    Simultaneous (Forbidden D J) D J := by
  intro T E t e sound
  obtain ⟨A, H, a, h, acts | probes⟩ := u T E t e
  · obtain ⟨_, _, _, _, _, _, d, r, b, p, q, y⟩ := acts
    exact (activation_impossible s h sound d r b p q y).elim
  refine ⟨A, a, ?_⟩
  intro H' h' M c
  obtain rfl := h.unique h'
  obtain ⟨r, b, cr, x, clear, k⟩ := probes M c
  refine ⟨r, b, cr, (row_clear_iff s cr x).mpr clear, x.accurate, ?_⟩
  intro n hn m B j U v z cz o
  exact (k _ hn m B j).excludes (segment_cut hn) ((cut_point limit _).mpr hn) v cz o

end
end OrdinalRecursion.Splitting.Friedman
