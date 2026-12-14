module

public import Friedberg_Muchnik_Ordinal_Recursion.HighBlocks

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

variable {β : Ordinal.{u}}

abbrev Predicate (β : Ordinal.{u}) := (Fin 5 → Obj β) → Prop
abbrev Checked (p : Predicate β) := Bounded Mem (coords 5) p

noncomputable section

open High (field fst fst_pair snd_pair trans_pair irreflexive)
open Eval (pair)
open Classical

def key (r : Obj β) := field 0 r
def code (r : Obj β) := field 1 r
variable [Balanced β]

def side (r : Obj β) : Bool := if field 2 r = zero then true else false
def input (k e z : Obj β) := pair (pair k e) z
def witness (r : Obj β) := input (key r) (code r) (field 3 r)
def pos (r : Obj β) := field 4 r
def neg (r : Obj β) := field 5 r
def proofOf (r : Obj β) := field 6 r
def nameProof (r : Obj β) := field 7 r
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

def ticket (n : Tick β) (i : Bool) (e z U V w a b t j c : Obj β) :=
  pair (number n) (pair e (pair (tag i) (pair z
    (pair U (pair V (pair w (pair a (pair b (pair t (pair j (pair c zero)))))))))))

theorem ticket_fields (n : Tick β) (i : Bool) (e z U V w a b t j c : Obj β) :
    let r := ticket n i e z U V w a b t j c
    key r = number n ∧ code r = e ∧ side r = i ∧ witness r = input (number n) e z ∧
    pos r = U ∧ neg r = V ∧ proofOf r = w ∧ nameProof r = a ∧ address r = b ∧ task r = t ∧
      block r = j ∧ splitProof r = c ∧ field 2 r = tag i := by
  dsimp only [key, code, side, witness, pos, neg, proofOf, nameProof, address, task,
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
  pairingCodes limit (kappa_limit limit) (block_le.trans (c_le limit)) closed_blocks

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

omit [Balanced β] in
theorem witness_eq {d r : Obj β} (h : witness d = witness r) :
    key d = key r ∧ code d = code r := Eval.pair_eq.1 (Eval.pair_eq.1 h).1

theorem fresh (X k e : Obj β) :
    ∃ z, ∀ d, Mem d X → witness d ≠ input k e z ∧ ¬ Mem (input k e z) (neg d) := by
  obtain ⟨j, m, t⟩ := level_with_zero X
  have h := level_trans (β := β) j
  refine ⟨level j, fun d hd => ?_⟩
  have g : Mem d (level j) := h.mem_trans hd m
  constructor
  · intro e
    have eq : field 3 d = level j := (Eval.pair_eq.1 e).2
    exact irreflexive _ (eq ▸ field_in h t g 3 : Mem (level j) (level j))
  · intro u
    have p : Mem (input k e (level j)) (level j) := h.mem_trans u (field_in h t g 5)
    exact irreflexive _ (trans_pair h p).2

end

end OrdinalRecursion.HighOrdinal

end
