module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelRange
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelChains

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L U K P Z T B W X Y x : Obj height.{u}} {E : Obj height.{u} → Obj height → Prop}
  {F S : Obj height.{u} → Prop} {γ : Ordinal.{u}}

theorem lex_final (u : Mem U rows) (o : Lex (block U) (bit true Z) (bit true W))
    (r : Mem x U) : ∃ y, Mem y U ∧ Included x y ∧
      ∀ K, Mem K U → Mem y K → Lex (block K) (bit true Z) (bit true W) := by
  have i (K) (k : Mem K U) : Included K U := fun _ m =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem u).isTransitive.mem_trans m k
  rcases o with o | ⟨z, m, a, b, p⟩
  · exact ⟨x, r, fun _ y => y, fun K k _ => .inl (fun z n => o z (block_incl (i K k) z n))⟩
  obtain ⟨v, t, rfl, w, d⟩ := productObj_iff.mp m
  have f : ∃ y, Mem y U ∧ Included x y ∧ Included v y := by
    rcases included_compare (Cut.of_mem (δ := alpha) u r) (Cut.of_mem (δ := alpha) u w) with q|q
    · exact ⟨v, w, q, fun _ h => h⟩
    exact ⟨x, r, fun _ h => h, q⟩
  obtain ⟨y, n, e, h⟩ := f
  refine ⟨y, n, e, fun K k j => .inr ⟨_, productObj_iff.mpr ⟨_, _, rfl, ?_, d⟩, a, b,
    fun z g => p z (block_incl (i K k) _ g)⟩⟩
  rcases Tame.compare (δ := alpha) (Cut.of_mem u w) (Cut.of_mem u n) with d|rfl|d
  · exact (((ZFSet.isOrdinal_toZFSet alpha).mem u).mem k).isTransitive.mem_trans d j
  · exact j
  exact (ZFSet.mem_irrefl _ (h _ d)).elim

theorem image_mono (L T : Obj height.{u}) (u : Mem U rows)
    (o : Lex (block U) (bit true Z) (bit true W)) :
    Included (localImage L U T Z) (localImage L U T W) := by
  intro x m
  obtain ⟨j, p⟩ := mem_image.mp m
  refine mem_image.mpr ⟨j, fun r n => ?_⟩
  obtain ⟨y, h, i, v⟩ := lex_final u o n
  obtain ⟨P, b, d, Q, q, z, t, g, a, l⟩ := p _ h
  refine ⟨P, b, d, Q, q, z, t, g, a, fun e w => ?_⟩
  have k := query_width q w
  obtain ⟨f, o'⟩ := l _ w
  have s := Cut.of_mem (δ := alpha) u k
  refine ⟨?_, o'.trans (block_inclusion s) (v _ k f)⟩
  rcases Tame.compare (δ := alpha) (Cut.of_mem u n) (Cut.of_mem u h) with c|rfl|c
  · exact ((ZFSet.isOrdinal_toZFSet alpha).mem s).isTransitive.mem_trans c f
  · exact f
  exact (ZFSet.mem_irrefl _ (i _ c)).elim

theorem range_chain (u : Mem U rows) (L T : Obj height.{u}) : Chain (localRange L U T) := by
  intro X x Y y
  obtain ⟨Z, _, rfl⟩ := (mem_range u).mp x
  obtain ⟨W, _, rfl⟩ := (mem_range u).mp y
  exact (lex_total (block U) (bit true Z) (bit true W)).imp (image_mono L T u) (image_mono L T u)

def Sound (L : Obj height.{u}) (S F : Obj height → Prop) (E : Obj height → Obj height → Prop) :=
  ∀ P Q z, Cut alpha z → Output E P Q z → Lists L F Q → Success S P

def Late (K Q : Obj height.{u}) := ∀ e, Mem e Q → Mem K (fst e)

def Frequent (L : Obj height.{u}) (S F : Obj height → Prop) (E : Obj height → Obj height → Prop) :=
  ∀ P, Success S P → ∀ K, Cut alpha K → ∃ Q z, Cut alpha z ∧ Output E P Q z ∧ Lists L F Q ∧ Late K Q

theorem image_sound (s : Sound L S F E) (t : Table E U T) (d : Mem x U)
    (a : Exact (fun z => ¬ F z) (block U) X) (b : Exact (fun z => ¬ S z) (block U) Y) :
    Included (localImage L U T X) Y := by
  intro r g
  obtain ⟨m, p⟩ := mem_image.mp g
  obtain ⟨P, i, j, Q, q, z, h, u, v, e⟩ := p _ d
  refine (b _).2 ⟨m, (s _ _ _ (Cut.of_mem t.1 h) ((t.read i q h).1 u) ⟨v, ?_⟩).2 _ j⟩
  intro w n
  have k : Included (fst w) U := fun _ y =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem t.1).isTransitive.mem_trans y (query_width q n)
  exact (e _ n).2.right (maximum_agree a (block_incl k))

def Supply (L : Obj height.{u}) (S F : Obj height → Prop) (E : Obj height → Obj height → Prop)
    (K U : Obj height) :=
  ∃ P Q z, Exact (fun z => ¬ S z) (block K) P ∧
    Mem z U ∧ Output E P Q z ∧ Lists L F Q ∧ Late K Q ∧ ∀ e, Mem e Q → Mem (fst e) U

theorem image_covers (hi : γ < omegaOne) (li : IsSuccLimit γ)
    (t : Table E (segment hi) T) (a : Exact (fun z => ¬ F z) (block (segment hi)) X)
    (b : Exact (fun z => ¬ S z) (block (segment hi)) Y)
    (p : ∀ j, ∀ hj : j < γ, Supply L S F E (segment (hj.trans hi)) (segment hi)) :
    Included Y (localImage L (segment hi) T X) := by
  intro x g
  obtain ⟨m, y⟩ := (b _).1 g
  refine mem_image.mpr ⟨m, fun r n => ?_⟩
  obtain ⟨j, hj, h⟩ := covers_cell hi li m
  obtain ⟨δ, hδ, rfl⟩ := (cut_iff limit ((alephL_lt.mpr hi).trans proper).le _).mp n
  obtain ⟨k, hk, l⟩ := alephL_cofinal li hδ
  have q := max_lt hj hk
  obtain ⟨P, Q, z, e, u, w, s, d, v⟩ := p _ q
  have i := segment_incl (q.trans hi) hi q.le
  have o := block_incl (segment_incl (hj.trans hi) (q.trans hi) (le_max_left _ _)) x h
  have y' := (e _).2 ⟨o, y⟩
  have m' := (mem_words_iff (block_small t.1)).2
    (show Included P (block (segment hi)) from fun _ r => block_incl i _ ((e _).1 r).1)
  have n' := query_mem t.1 s.1 v
  refine ⟨P, m', y', Q, n', z, u, (t.read m' n' u).2 w, s.1, fun r' g' => ?_⟩
  have h' := v r' g'
  have k' := Cut.of_mem (δ := alpha) t.1 h'
  have j' : Included (fst r') (segment hi) := fun _ w =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem t.1).isTransitive.mem_trans w h'
  have o' := l.trans_le (alephL_mono.monotone (le_max_right j k))
  exact ⟨((ZFSet.isOrdinal_toZFSet alpha).mem k').isTransitive.mem_trans
    ((point_mem limit _ _).2 o') (d _ g'),
    (s.2 _ g').right (maximum_agree a (block_incl j')).flip⟩

end OrdinalRecursion.Splitting.Friedman.Levels
