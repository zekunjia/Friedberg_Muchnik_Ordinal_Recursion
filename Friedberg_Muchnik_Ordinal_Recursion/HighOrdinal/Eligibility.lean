module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Records

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open High (field)
open Eval (pair)

variable {β : Ordinal.{u}} [Balanced β]

noncomputable section

def Valid (L r : Obj β) : Prop :=
  ProgramCheck (address r) (pair (task r) (High.field 1 r)) (High.field 7 r) ∧
    Cut (kappa β) (High.field 0 r) ∧ splitTest β ![High.field 0 r, field 2 r, block r, zero, splitProof r] ∧
    Eligible L (block r) (address r)

def Higher (d r : Obj β) : Prop := Mem (High.field 0 d) (High.field 0 r)

def Same (d r : Obj β) : Prop :=
  High.field 0 d = High.field 0 r ∧ address d = address r

def place (r : Obj β) := index (High.field 0 r)

variable {L M d r : Obj β}

theorem Valid.key_eq (h : Valid L r) : High.field 0 r = number (index (High.field 0 r)) := by
  obtain ⟨n, hn⟩ := cut_number (i := High.field 0 r) (Ordinal.toZFSet_subset_toZFSet_iff.2
    block_le h.2.1)
  rw [hn, index_number]

theorem Valid.small (h : Valid L r) : (place r).val < kappa β := by
  have t := h.2.1
  rw [h.key_eq] at t
  exact Ordinal.toZFSet_mem_toZFSet_iff.1 t

theorem Valid.named (h : Valid L r) : Program (address r) (pair (task r) (High.field 1 r)) :=
  (program_iff _ _).2 ⟨_, h.1⟩

theorem Valid.split (h : Valid L r) : (directory β).split (High.field 0 r) (field 2 r) (block r) :=
  (split_spec.2 _ _ _).2 ⟨_, h.2.2.1⟩

theorem Valid.fixed (hd : Valid L d) (hr : Valid M r) (e : High.field 0 d = High.field 0 r) :
    side d = side r ∧ block d = block r := by
  have q := hd.split
  rw [e] at q
  obtain ⟨t, f⟩ := (directory β).unique _ _ _ _ _ q hr.split
  exact ⟨by rw [side, side, t], f⟩

theorem Valid.identifies (hd : Valid L d) (hr : Valid M r) (e : address d = address r) :
    task d = task r ∧ High.field 1 d = High.field 1 r := by
  have q := hd.named
  rw [e] at q
  exact Eval.pair_eq.1 (program_spec.2.single _ _ _ q hr.named)

theorem Valid.equal_place (hd : Valid L d) (hr : Valid M r) (e : place d = place r) :
    High.field 0 d = High.field 0 r :=
  hd.key_eq.trans ((congrArg number e).trans hr.key_eq.symm)

theorem higher_iff (hd : Valid L d) (hr : Valid M r) :
    Higher d r ↔ place d < place r :=
  (congr (congrArg Mem hd.key_eq) hr.key_eq).to_iff.trans number_mem

theorem Same.place_eq (h : Same d r) : place d = place r := congrArg index h.1

def Entry (X : Obj β) (i : Bool) (x : Obj β) : Prop :=
  ∃ d, Mem d X ∧ IsTest d ∧ side d = i ∧ witness d = x

def Positive (X r : Obj β) : Prop := ∀ x, Mem x (High.field 4 r) → Entry X (!side r) x
def Negative (X r : Obj β) : Prop := ∀ x, Mem x (High.field 5 r) → ¬ Entry X (!side r) x

def TestReady (p : Predicate β) (X r : Obj β) : Prop :=
  IsTest r ∧ p ![High.field 1 r, witness r, High.field 4 r, High.field 5 r, High.field 6 r] ∧
    Positive X r ∧ Negative X r ∧
    (∀ d, Mem d X → Higher d r → ¬ Mem (witness r) (High.field 5 d)) ∧
    (∀ d, Mem d X → Same d r → ¬ Negative X d)

def Protection (X r : Obj β) : Prop :=
  ¬ IsTest r ∧ High.field 5 r = High.field 1 r ∧ ∀ d, Mem d X → ¬ Same d r

def Ready (p : Predicate β) (L X r : Obj β) : Prop :=
  Valid L r ∧ (TestReady p X r ∨ Protection X r)

def Win (p : Predicate β) (L X r : Obj β) : Prop :=
  Mem r L ∧ Ready p L X r ∧ ∀ d, Mem d L → Ready p L X d → ¬ Higher d r

end

end OrdinalRecursion.HighOrdinal

end
