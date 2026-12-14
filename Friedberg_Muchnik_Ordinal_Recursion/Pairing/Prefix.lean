module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Internal
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Stages
public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Order

namespace OrdinalRecursion.Pairing

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β τ i a b x y : Ordinal.{u}}

noncomputable def row (i : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.pair i.toZFSet (ZFSet.pair (unpair i).1.toZFSet (unpair i).2.toZFSet)

noncomputable def unpairGraph (τ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio τ => row i.val

theorem mem_unpairGraph {z : ZFSet.{u}} : z ∈ unpairGraph τ ↔ ∃ i < τ, z = row i := by
  rw [unpairGraph, mem_range]
  exact ⟨fun ⟨i, he⟩ => ⟨i.val, i.property, he.symm⟩,
    fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he.symm⟩⟩

theorem mem_unpairGraph_pair :
    ZFSet.pair i.toZFSet (ZFSet.pair a.toZFSet b.toZFSet) ∈ unpairGraph τ ↔
    i < τ ∧ code a b = i := by
  rw [mem_unpairGraph]
  constructor
  · rintro ⟨j, hj, he⟩
    rw [row, pair_inj, pair_inj, toZFSet_injective.eq_iff, toZFSet_injective.eq_iff,
      toZFSet_injective.eq_iff] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    exact ⟨hj, code_unpair _⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨_, hi, by rw [row, unpair_code]⟩

theorem unpairGraph_succ (τ : Ordinal.{u}) :
    unpairGraph (succ τ) = insert (row τ) (unpairGraph τ) := by
  ext z
  rw [mem_unpairGraph, mem_insert_iff, mem_unpairGraph]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (lt_succ_iff.mp hi).eq_or_lt with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr ⟨i, ht, rfl⟩
  · rintro (he | ⟨i, hi, he⟩)
    · exact ⟨τ, lt_succ τ, he⟩
    · exact ⟨i, hi.trans (lt_succ _), he⟩

theorem row_mem_S (h : IsSuccLimit β) (hi : i < β) : row i ∈ S β :=
  pair_mem_S ((toZFSet_mem_S h).mpr hi) (pair_mem_S
    ((toZFSet_mem_S h).mpr ((fst_le i).trans_lt hi))
    ((toZFSet_mem_S h).mpr ((snd_le i).trans_lt hi)))

def MaxBefore (a b x y : Obj β) : Prop :=
  (Mem a x ∧ Mem b x) ∨ (Mem a y ∧ Mem b y)

def Before (a b x y : Obj β) : Prop :=
  MaxBefore a b x y ∨ ((¬ MaxBefore a b x y ∧ ¬ MaxBefore x y a b) ∧
    (Mem a x ∨ (a = x ∧ Mem b y)))

theorem maxBefore_point (h : IsSuccLimit β) (ha : a < β) (hb : b < β)
    (hx : x < β) (hy : y < β) :
    MaxBefore (point h ha) (point h hb) (point h hx) (point h hy) ↔ max a b < max x y := by
  rw [MaxBefore, point_mem, point_mem, point_mem, point_mem, lt_max_iff,
    max_lt_iff, max_lt_iff]

theorem before_point (h : IsSuccLimit β) (ha : a < β) (hb : b < β)
    (hx : x < β) (hy : y < β) :
    Before (point h ha) (point h hb) (point h hx) (point h hy) ↔ code a b < code x y := by
  rw [Before, maxBefore_point, maxBefore_point, point_mem, point_eq, point_mem, code_lt_iff,
    not_lt, not_lt, and_comm (a := max x y ≤ max a b), ← le_antisymm_iff]

def Matches (t H i x y : Obj β) : Prop :=
  ∀ a, Mem a t → ∀ b, Mem b t →
    (Before a b x y ↔ ∃ j, Mem j i ∧ TripleAt H j a b)

def Clean (t H : Obj β) : Prop :=
  ∀ z, Mem z H → ∃ i, Mem i t ∧ ∃ a, Mem a t ∧ ∃ b, Mem b t ∧
    z = Eval.pair i (Eval.pair a b)

def Check (t H : Obj β) : Prop :=
  t.val.IsOrdinal ∧ Clean t H ∧
    ∀ i, Mem i t → ∀ a, Mem a t → ∀ b, Mem b t → (TripleAt H i a b ↔ Matches t H i a b)

def Prefix (t H : Obj β) : Prop := ∃ τ < β, τ.toZFSet = t.val ∧ H.val = unpairGraph τ

def Decode (x a b : Obj β) : Prop :=
  ∃ i < β, i.toZFSet = x.val ∧ (unpair i).1.toZFSet = a.val ∧ (unpair i).2.toZFSet = b.val

section Formulas

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {t H j k l m : Γ → Obj β}

theorem bounded_equiv {p q : Γ → Prop} (hp : Bounded Mem v p) (hq : Bounded Mem v q) :
    Bounded Mem v (fun w => p w ↔ q w) := by
  apply ((hp.conj hq).disj (hp.neg.conj hq.neg)).congr
  intro w
  constructor
  · rintro (⟨h, g⟩ | ⟨h, g⟩)
    · exact ⟨fun _ => g, fun _ => h⟩
    · exact ⟨fun e => (h e).elim, fun e => (g e).elim⟩
  · intro he
    by_cases h : p w
    · exact Or.inl ⟨h, he.mp h⟩
    · exact Or.inr ⟨h, mt he.mpr h⟩

theorem bounded_maxBefore (hj : Term v j) (hk : Term v k) (hl : Term v l) (hm : Term v m) :
    Bounded Mem v (fun w => MaxBefore (j w) (k w) (l w) (m w)) :=
  ((Bounded.mem hj hl).conj (.mem hk hl)).disj ((Bounded.mem hj hm).conj (.mem hk hm))

theorem bounded_before (hj : Term v j) (hk : Term v k) (hl : Term v l) (hm : Term v m) :
    Bounded Mem v (fun w => Before (j w) (k w) (l w) (m w)) :=
  (bounded_maxBefore hj hk hl hm).disj
    (((bounded_maxBefore hj hk hl hm).neg.conj (bounded_maxBefore hl hm hj hk).neg).conj
      ((Bounded.mem hj hl).disj ((Bounded.eq hj hl).conj (.mem hk hm))))

theorem bounded_matches (ht : Term v t) (hH : Term v H)
    (hj : Term v j) (hk : Term v k) (hl : Term v l) :
    Bounded Mem v (fun w => Matches (t w) (H w) (j w) (k w) (l w)) := by
  have a := Term.last (v := v)
  have b := Term.last (v := Bind v)
  exact .ball ht (.ball ht.lift (bounded_equiv
    (bounded_before a.lift b hk.lift.lift hl.lift.lift)
    (hj.lift.lift.simple.bex (bounded_tripleAt hH.lift.lift.lift .last a.lift.lift b.lift))))

theorem bounded_clean (ht : Term v t) (hH : Term v H) :
    Bounded Mem v (fun w => Clean (t w) (H w)) := by
  have z := Term.last (v := v)
  have i := Term.last (v := Bind v)
  have a := Term.last (v := Bind (Bind v))
  exact .ball hH (ht.lift.simple.bex (ht.lift.lift.simple.bex (ht.lift.lift.lift.simple.bex
    (z.lift.lift.lift.simple.eq (Eval.simple_pair i.lift.lift.simple (a.lift.simple_pair .last))))))

theorem bounded_check (ht : Term v t) (hH : Term v H) :
    Bounded Mem v (fun w => Check (t w) (H w)) := by
  have i := Term.last (v := v)
  have a := Term.last (v := Bind v)
  have g := hH.lift.lift.lift
  exact (Bounded.ordinal ht).conj ((bounded_clean ht hH).conj
    (.ball ht (.ball ht.lift (.ball ht.lift.lift (bounded_equiv
      (bounded_tripleAt g i.lift.lift a.lift .last)
      (bounded_matches ht.lift.lift.lift g i.lift.lift a.lift .last))))))

end Formulas

section Verification

variable {H : Obj β} (h : IsSuccLimit β) (ht : τ < β)

theorem entry_unpairGraph (hH : H.val = unpairGraph τ) (hi : i < β) (hx : x < β) (hy : y < β) :
    TripleAt H (point h hi) (point h hx) (point h hy) ↔ i < τ ∧ code x y = i := by
  unfold TripleAt Eval.triple Mem
  rw [hH, Eval.pair_val, Eval.pair_val]
  exact mem_unpairGraph_pair

theorem matches_iff (hi : i < τ) (hx : x < τ) (hy : y < τ)
    (ih : ∀ j (hj : j < i) a (ha : a < τ) b (hb : b < τ),
      TripleAt H (point h ((hj.trans hi).trans ht)) (point h (ha.trans ht))
        (point h (hb.trans ht)) ↔ code a b = j) :
    Matches (point h ht) H (point h (hi.trans ht))
      (point h (hx.trans ht)) (point h (hy.trans ht)) ↔ code x y = i := by
  have prev (a b : Ordinal.{u}) (ha : a < τ) (hb : b < τ) :
      (∃ j, Mem j (point h (hi.trans ht)) ∧
        TripleAt H j (point h (ha.trans ht)) (point h (hb.trans ht))) ↔ code a b < i := by
    constructor
    · rintro ⟨j, hj, he⟩
      obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans ht).le j).mp hj
      exact ((ih k hk a ha b hb).mp he).trans_lt hk
    · intro he
      exact ⟨point h ((he.trans hi).trans ht), (point_mem h _ _).mpr he,
        (ih _ he a ha b hb).mpr rfl⟩
  constructor
  · intro hm
    have same (a b : Ordinal.{u}) (ha : a < τ) (hb : b < τ) :
        code a b < code x y ↔ code a b < i := by
      have hh := hm (point h (ha.trans ht)) ((point_mem h _ _).mpr ha)
        (point h (hb.trans ht)) ((point_mem h _ _).mpr hb)
      rw [before_point, prev a b ha hb] at hh
      exact hh
    apply le_antisymm
    · apply le_of_not_gt
      intro hbad
      have hh := same _ _ ((fst_le i).trans_lt hi) ((snd_le i).trans_lt hi)
      rw [code_unpair] at hh
      exact lt_irrefl _ (hh.mp hbad)
    · exact le_of_not_gt fun hbad => lt_irrefl _ ((same x y hx hy).mpr hbad)
  · intro he u hu v hv
    obtain ⟨a, ha, rfl⟩ := (cut_iff h ht.le u).mp hu
    obtain ⟨b, hb, rfl⟩ := (cut_iff h ht.le v).mp hv
    rw [before_point, prev a b ha hb, he]

def CorrectRows (h : IsSuccLimit β) (ht : τ < β) (H : Obj β) : Prop :=
  ∀ i (hi : i < τ) a (ha : a < τ) b (hb : b < τ),
    TripleAt H (point h (hi.trans ht)) (point h (ha.trans ht)) (point h (hb.trans ht)) ↔
      code a b = i

theorem graph_iff : H.val = unpairGraph τ ↔ Clean (point h ht) H ∧ CorrectRows h ht H := by
  constructor
  · intro hH
    refine ⟨?_, fun i hi a ha b hb =>
      (entry_unpairGraph h hH (hi.trans ht) (ha.trans ht) (hb.trans ht)).trans (and_iff_right hi)⟩
    intro z hz
    change z.val ∈ H.val at hz
    rw [hH, mem_unpairGraph] at hz
    obtain ⟨i, hi, he⟩ := hz
    have hx := (fst_le i).trans_lt hi
    have hy := (snd_le i).trans_lt hi
    exact ⟨point h (hi.trans ht), (point_mem h _ _).mpr hi,
      point h (hx.trans ht), (point_mem h _ _).mpr hx,
      point h (hy.trans ht), (point_mem h _ _).mpr hy, Subtype.ext he⟩
  · rintro ⟨clean, rows⟩
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk, u, hu, v, hv, he⟩ := clean (objOfMem (y := H) hz) hz
      obtain ⟨i, hi, rfl⟩ := (cut_iff h ht.le k).mp hk
      obtain ⟨a, ha, rfl⟩ := (cut_iff h ht.le u).mp hu
      obtain ⟨b, hb, rfl⟩ := (cut_iff h ht.le v).mp hv
      have eq := congrArg Subtype.val he
      change z = _ at eq
      rw [eq] at hz
      have hc := (rows _ hi _ ha _ hb).mp hz
      rw [eq, Eval.pair_val, Eval.pair_val]
      exact mem_unpairGraph_pair.mpr ⟨hi, hc⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_unpairGraph.mp hz
      have he :=
        (rows i hi _ ((fst_le i).trans_lt hi) _ ((snd_le i).trans_lt hi)).mpr (code_unpair i)
      exact he

theorem check_point : Check (point h ht) H ↔ H.val = unpairGraph τ := by
  rw [graph_iff h ht]
  constructor
  · rintro ⟨_, clean, ok⟩
    refine ⟨clean, ?_⟩
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi a ha b hb
      exact (ok _ ((point_mem h _ _).mpr hi) _ ((point_mem h _ _).mpr ha)
        _ ((point_mem h _ _).mpr hb)).trans (matches_iff h ht hi ha hb
          fun j hj => ih j hj (hj.trans hi))
  · rintro ⟨clean, rows⟩
    refine ⟨isOrdinal_toZFSet _, clean, ?_⟩
    intro k hk u hu v hv
    obtain ⟨i, hi, rfl⟩ := (cut_iff h ht.le k).mp hk
    obtain ⟨a, ha, rfl⟩ := (cut_iff h ht.le u).mp hu
    obtain ⟨b, hb, rfl⟩ := (cut_iff h ht.le v).mp hv
    exact (rows _ hi _ ha _ hb).trans (matches_iff h ht hi ha hb
      (fun j hj => rows j (hj.trans hi))).symm

include h

theorem check_iff {t : Obj β} : Check t H ↔ Prefix t H := by
  constructor
  · intro hc
    obtain ⟨τ, ht, rfl⟩ := (cut_iff h le_rfl t).mp ((cut_top h t).mpr hc.1)
    exact ⟨τ, ht, rfl, (check_point h ht).mp hc⟩
  · rintro ⟨τ, ht, he, hH⟩
    have eq : t = point h ht := Subtype.ext he.symm
    exact eq.symm ▸ (check_point h ht).mpr hH

theorem bounded_prefix {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {t H : Γ → Obj β}
    (ht : Term v t) (hH : Term v H) : Bounded Mem v (fun w => Prefix (t w) (H w)) :=
  (bounded_check ht hH).congr fun _ => check_iff h

theorem native_prefix : Native2 (@Mem β) Prefix :=
  .matrix (bounded_prefix h (.coord 0) (.coord 1))

end Verification

theorem unpairGraph_limit_mem (h : IsSuccLimit β) (ht : τ < β) (hl : IsSuccLimit τ)
    (ih : ∀ ν < τ, unpairGraph ν ∈ S τ) : unpairGraph τ ∈ S β := by
  let D := point h ht
  let B : Obj β := ⟨S τ, by rw [← C_eq_S hl]; exact (C_mem_S h).mpr ht⟩
  let p (z : Obj β) := ∃ i, Mem i D ∧ ∃ H, Mem H B ∧ Prefix i H ∧ Mem z H
  have bp : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have i := Term.last (v := coords (α := Obj β) 1)
    exact (Term.param D).simple.bex ((Term.param B).simple.bex
      ((bounded_prefix h i.lift .last).conj (.mem z.lift.lift .last)))
  obtain ⟨V, hV⟩ := Bounded.separate (p := p) bp B
  have eq : V.val = unpairGraph τ := by
    ext z
    constructor
    · intro hz
      obtain ⟨_, i, hi, H, _, ⟨ν, _, he, hh⟩, hzH⟩ :=
        (hV (objOfMem (y := V) hz)).mp hz
      change i.val ∈ τ.toZFSet at hi
      rw [← he, toZFSet_mem_toZFSet_iff] at hi
      change z ∈ H.val at hzH
      rw [hh, mem_unpairGraph] at hzH
      obtain ⟨j, hj, eq⟩ := hzH
      exact mem_unpairGraph.mpr ⟨j, hj.trans hi, eq⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_unpairGraph.mp hz
      have hs := hl.succ_lt hi
      let H : Obj β := ⟨unpairGraph (succ i), S_mono ht.le (ih _ hs)⟩
      let z : Obj β := ⟨row i, row_mem_S h (hi.trans ht)⟩
      exact (hV z).mpr ⟨row_mem_S hl hi, point h (hs.trans ht), (point_mem h _ _).mpr hs,
        H, ih _ hs, ⟨_, hs.trans ht, rfl, rfl⟩, mem_unpairGraph.mpr ⟨i, lt_succ i, rfl⟩⟩
  exact eq ▸ V.property

theorem unpairGraph_mem_S (h : IsSuccLimit β) (ht : τ < β) : unpairGraph τ ∈ S β := by
  induction τ using Ordinal.limitRecOn generalizing β with
  | zero =>
    have e : unpairGraph (0 : Ordinal.{u}) = ∅ := by ext z; simp [mem_unpairGraph]
    rw [e]
    exact empty_mem_S h
  | add_one τ ih =>
    have he := (lt_succ τ).trans ht
    rw [← succ_eq_add_one, unpairGraph_succ]
    exact (S_rudClosed β).insert (row_mem_S h he) (ih h he)
  | limit τ hl ih => exact unpairGraph_limit_mem h ht hl (fun ν hn => ih ν hn hl hn)

theorem prefix_total (h : IsSuccLimit β) (ht : τ < β) :
    ∃! H, Prefix (point h ht) H := by
  refine ⟨⟨unpairGraph τ, unpairGraph_mem_S h ht⟩, ⟨τ, ht, rfl, rfl⟩, ?_⟩
  rintro H ⟨ν, _, he, hh⟩
  have he' : ν = τ := toZFSet_injective he
  exact Subtype.ext (hh.trans (congrArg unpairGraph he'))

theorem lookup_iff (h : IsSuccLimit β) (x a b : Obj β) :
    (∃ t H, Prefix t H ∧ TripleAt H x a b) ↔ Decode x a b := by
  constructor
  · rintro ⟨_, H, ⟨τ, ht, _, eq⟩, he⟩
    unfold TripleAt Eval.triple Mem at he
    rw [eq, mem_unpairGraph] at he
    obtain ⟨i, hi, he⟩ := he
    rw [Eval.pair_val, Eval.pair_val, row, pair_inj, pair_inj] at he
    exact ⟨i, hi.trans ht, he.1.symm, he.2.1.symm, he.2.2.symm⟩
  · rintro ⟨i, hi, hx, ha, hb⟩
    have ht := h.succ_lt hi
    refine ⟨point h ht, ⟨unpairGraph (succ i), unpairGraph_mem_S h ht⟩, ⟨_, ht, rfl, rfl⟩, ?_⟩
    unfold TripleAt Eval.triple Mem
    rw [Eval.pair_val, Eval.pair_val, ← hx, ← ha, ← hb]
    exact mem_unpairGraph.mpr ⟨i, lt_succ i, rfl⟩

theorem native_decode (h : IsSuccLimit β) : Native3 (@Mem β) Decode := by
  have x := @Term.coord (Obj β) 3
  have t := Term.last (v := coords (α := Obj β) 3)
  exact (SigmaOne.matrix ((bounded_prefix h t.lift .last).conj
    (bounded_tripleAt .last (x 0).lift.lift (x 1).lift.lift (x 2).lift.lift))).ex.ex.congr
    (fun _ => lookup_iff h _ _ _)

theorem decode_point (h : IsSuccLimit β) (hi : i < β) (ha : a < β) (hb : b < β) :
    Decode (point h hi) (point h ha) (point h hb) ↔ code a b = i := by
  constructor
  · rintro ⟨j, _, e, f, g⟩
    have h₁ : j = i := toZFSet_injective e
    have h₂ : (unpair j).1 = a := toZFSet_injective f
    have h₃ : (unpair j).2 = b := toZFSet_injective g
    rw [← h₁, ← h₂, ← h₃, code_unpair]
  · rintro rfl
    exact ⟨_, hi, rfl, by rw [unpair_code]; rfl, by rw [unpair_code]; rfl⟩

def Value (x z : Obj β) : Prop :=
  ∃ i < β, i.toZFSet = x.val ∧ ZFSet.pair (unpair i).1.toZFSet (unpair i).2.toZFSet = z.val

theorem native_value (h : IsSuccLimit β) : Native2 (@Mem β) Value := by
  have x := @Term.coord (Obj β) 2
  have k := Term.last (v := coords (α := Obj β) 2)
  refine ((native_decode h).apply (x 0).lift.lift k.lift .last |>.conj
    (.matrix ((k.lift.simple_pair .last).eq (x 1).lift.lift.simple))).ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨a, b, ⟨i, hi, hx, ha, hb⟩, he⟩
    have eq := congrArg Subtype.val he
    rw [Eval.pair_val, ← ha, ← hb] at eq
    exact ⟨i, hi, hx, eq⟩
  · rintro ⟨i, hi, hx, he⟩
    exact ⟨point h ((fst_le i).trans_lt hi), point h ((snd_le i).trans_lt hi),
      ⟨i, hi, hx, rfl, rfl⟩, Subtype.ext he⟩

end

end OrdinalRecursion.Pairing
