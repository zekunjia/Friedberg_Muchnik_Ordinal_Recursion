module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Large
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Read

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {Z D S B : Γ → Obj β}

variable (t : Labels h l ρ) (d : Displays h)

noncomputable def lastIndex (x : Obj β) :=
  snd (snd (snd (snd (snd (snd (snd x))))))

def Fails (L : ObjRel4 β) (T : Ordinal.{u} → Ordinal.{u}) (a x : Obj β) : Prop :=
  ∃ U, d.ReadSupport l (snd a) (field 0 x) U ∧
    ¬ Batch.Large h l L T (fst a) (field 1 x) (lastIndex x)
      (meet U (t.region (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (field 1 x)))

def BigTable (L : ObjRel4 β) (T : Ordinal.{u} → Ordinal.{u})
    (z display bound B : Obj β) : Prop :=
  Tabulate 7 false (t.Fails d L T) (Eval.pair z display) bound B

theorem fails_native (env : Batch.Environment h l L O) (scale : RegularScale β T) :
    Native2 Mem (t.Fails d L T) := by
  have a := (@Term.coord (Obj β) 2 0).lift.simple
  have x := (@Term.coord (Obj β) 2 1).lift.simple
  have r := t.simple_region (simple_field 2 x) (simple_field 3 x) (simple_field 4 x)
    (simple_field 5 x) (simple_field 6 x) (simple_field 1 x)
  have i :=
    simple_snd (simple_snd (simple_snd (simple_snd (simple_snd (simple_snd (simple_snd x))))))
  have m := (env.not_large h l scale).on_simple (simple_fst a) (simple_field 1 x) i
    (Term.last.simple.meet r)
  exact ((d.simple_readSupport l (simple_snd a) (simple_field 0 x) Term.last.simple).conj m).ex

theorem big_total (env : Batch.Environment h l L O) (scale : RegularScale β T)
    (z display : Obj β) {s : Obj β} (cs : Cut (projectum β) s) :
    ∃! B, t.BigTable d L T z display s B :=
  tabulate_total h l 7 false (t.fails_native d env scale) (Eval.pair z display) cs

theorem big_strict (env : Batch.Environment h l L O) (scale : RegularScale β T)
    (z : Simple v Z) (g : Simple v D) (s : Simple v S) (b : Simple v B) :
    SigmaTwo Mem v (fun w => t.BigTable d L T (Z w) (D w) (S w) (B w)) :=
  tabulate_strict h l 7 false (t.fails_native d env scale) (Eval.simple_pair z g) s b

variable {z display s G q i k y b m r j U : Obj β}

theorem big_iff (tb : t.BigTable d L T z display s G)
    (p : d.ReadSupport l display q U) (hq : Mem q s) (hi : Mem i s) (hk : Mem k s)
    (hy : Mem y s) (hb : Mem b s) (hm : Mem m s) (hr : Mem r s) (hj : Mem j s) :
    BigAt G q i k y b m r j ↔ Batch.Large h l L T z i j (meet U (t.region k y b m r i)) := by
  have box : Mem (bigKey q i k y b m r j) (Box 7 s) := by
    simp only [Box, bigKey, Eval.triple, pair_prod]
    exact ⟨hq, hi, hk, hy, hb, hm, hr, hj⟩
  rw [BigAt, tb.2, and_iff_right box]
  simp only [SignedProp, Bool.false_eq_true, ↓reduceIte, Fails, field,
    lastIndex, bigKey, Eval.triple,
    fst_pair, snd_pair]
  exact ⟨fun no => Classical.byContradiction fun e => no ⟨U, p, e⟩, by
    rintro g ⟨V, a, r⟩
    exact r ((d.readSupport_unique l p a) ▸ g)⟩

end
end OrdinalRecursion.Long.Labels
