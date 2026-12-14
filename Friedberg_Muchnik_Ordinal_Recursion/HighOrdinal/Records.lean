module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Blocks

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}}

abbrev Predicate (β : Ordinal.{u}) := (Fin 5 → Obj β) → Prop
abbrev Checked (p : Predicate β) := Bounded Mem (coords 5) p

noncomputable section

open High (field fst fst_pair snd_pair trans_pair irreflexive)
open Eval (pair)

variable [Balanced β]

open Classical in
def side (r : Obj β) : Bool := if field 2 r = zero then true else false
def witness (r : Obj β) := Eval.leftTriple (High.field 0 r) (High.field 1 r) (field 3 r)
def address (r : Obj β) := field 8 r
def task (r : Obj β) := field 9 r
def block (r : Obj β) := field 10 r
def splitProof (r : Obj β) := field 11 r
def IsTest (r : Obj β) : Prop := task r = zero

def tag (i : Bool) : Obj β := if i then zero else (ops limit).singleton zero

theorem tag_zero (i : Bool) : tag (β := β) i = zero ↔ i = true := by
  cases i
  · refine iff_of_false (fun h => ?_) Bool.false_ne_true
    have hz : Mem zero (tag (β := β) false) := ((ops limit).singleton_spec _ _).2 rfl
    exact zero_empty _ (h ▸ hz : Mem (zero (β := β)) zero)
  · exact iff_of_true rfl rfl

/-- A ticket encodes one proposed action. Slots 0–3 hold the priority number, program
parameter `e`, side tag and payload `z`. The test input `witness` combines slots 0, 1 and 3.
Slots 4–7 hold the positive and negative supports and the test and naming witnesses.
Slots 8–11 hold the address, task, block and splitting witness. -/
def ticket (n : CofinalityIndex β) (i : Bool) (e z U V w a b t j c : Obj β) :=
  pair (number n) (pair e (pair (tag i) (pair z
    (pair U (pair V (pair w (pair a (pair b (pair t (pair j (pair c zero)))))))))))

theorem ticket_fields (n : CofinalityIndex β) (i : Bool) (e z U V w a b t j c : Obj β) :
    let r := ticket n i e z U V w a b t j c
    High.field 0 r = number n ∧ High.field 1 r = e ∧ side r = i ∧
      witness r = Eval.leftTriple (number n) e z ∧
    High.field 4 r = U ∧ High.field 5 r = V ∧ High.field 6 r = w ∧ High.field 7 r = a ∧
      address r = b ∧ task r = t ∧
      block r = j ∧ splitProof r = c ∧ field 2 r = tag i := by
  dsimp only [side, witness, address, task,
    block, splitProof, ticket]
  simp only [field, fst_pair, snd_pair, tag_zero]
  cases i <;> simp

open Ordinal

theorem tag_cut (i : Bool) : Cut (kappa β) (tag (β := β) i) := by
  have h := kappa_limit (limit (β := β))
  cases i
  · apply mem_toZFSet_iff.2
    refine ⟨1, ?_, ?_⟩
    · simpa only [Order.succ_eq_add_one, zero_add] using h.succ_lt h.pos
    · change (1 : Ordinal.{u}).toZFSet = ({∅} : ZFSet)
      rw [← zero_add (1 : Ordinal.{u}), toZFSet_add_one, toZFSet_zero]
      rfl
  · exact mem_toZFSet_iff.2 ⟨0, h.pos, toZFSet_zero⟩

theorem closed_blocks : ClosedPairs (kappa β) := by
  have h := limit (β := β)
  rcases (kappa_spec h).1.eq_or_lt with e | t
  · rw [e]
    exact fun _ _ => Pairing.code_lt_projectum h
  have a : MCardinal β (kappa β) := by
    refine ⟨t.trans_le (projectum_le h), ?_⟩
    rintro δ hd ⟨g, hg, inj⟩
    obtain ⟨f, hf, cof⟩ := strict_cofinal_map h
    have m := hg.inverse_internal h inj (kappa_limit h).pos
    obtain ⟨b, hb, bd⟩ := (hf.comp h m.native.toStrict).bounded h hd
    obtain ⟨i, hi, ge⟩ := cof b hb
    have v := bd _ (hg.maps i hi)
    rw [Function.comp_apply, InternalMap.inverse_left inj hi] at v
    exact v.not_ge ge
  exact fun _ _ => Pairing.code_lt_cardinal h a (omega0_le_of_isSuccLimit (kappa_limit h))

def directory (β : Ordinal.{u}) [Balanced β] : OrdinalCodes β (kappa β) :=
  pairingCodes limit (kappa_limit limit) (block_le.trans (sigmaOneCof_le limit)) closed_blocks

theorem split_matrix :
    ∃ p : Predicate β, Checked p ∧ ∀ k t j, (directory β).split k t j ↔
      ∃ w, p ![k, t, j, zero, w] := by
  have g : Native4 Mem (fun k t j _ => (directory β).split k t j) :=
    (directory β).native.apply (.coord 0) (.coord 1) (.coord 2)
  obtain ⟨p, hp, e⟩ := g.packed limit
  exact ⟨p, hp, fun k t j => e k t j zero⟩

def splitTest (β : Ordinal.{u}) [Balanced β] : Predicate β := Classical.choose split_matrix

theorem split_spec : Checked (splitTest β) ∧ ∀ k t j, (directory β).split k t j ↔
    ∃ w, splitTest β ![k, t, j, zero, w] := Classical.choose_spec split_matrix

theorem fresh (X k e : Obj β) :
    ∃ z, ∀ d, Mem d X → witness d ≠ Eval.leftTriple k e z ∧
      ¬ Mem (Eval.leftTriple k e z) (High.field 5 d) := by
  obtain ⟨j, m, t⟩ := level_with_zero X
  have h := level_trans (β := β) j
  refine ⟨level j, fun d hd => ?_⟩
  have g : Mem d (level j) := h.mem_trans hd m
  constructor
  · intro e
    have eq : field 3 d = level j := (Eval.pair_eq.1 e).2
    exact irreflexive _ (eq ▸ field_in h t g 3 : Mem (level j) (level j))
  · intro u
    have p : Mem (Eval.leftTriple k e (level j)) (level j) := h.mem_trans u (field_in h t g 5)
    exact irreflexive _ (trans_pair h p).2

end

end OrdinalRecursion.HighOrdinal

end
