module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Strict
public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Semantics

namespace OrdinalRecursion.Transcript

@[expose] public section

open Order Eval

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {D W B D' W' B' r : Obj β} {Q : Obj β → Obj β → Obj β → Prop}

def Covered (D W B : Obj β) : Prop :=
  ∀ r, Mem r D → ∃ A, Mem A B ∧ ∃ z, Mem z B ∧ Mem (pair r (pair A z)) W

def Sound (Q : Obj β → Obj β → Obj β → Prop) (D W : Obj β) : Prop :=
  ∀ r A z, Mem (pair r (pair A z)) W → Extends A D ∧ ¬ Q A r z

def Checked (Q : Obj β → Obj β → Obj β → Prop) (D W B : Obj β) : Prop :=
  Covered D W B ∧ Sound Q D W

def Derives (Q : Obj β → Obj β → Obj β → Prop) (r : Obj β) : Prop :=
  ∃ D W B, Checked Q D W B ∧ Mem r D

theorem covered_bounded {D W B : Γ → Obj β} (hd : Term v D) (hw : Term v W)
    (hb : Term v B) : Bounded Mem v (fun w => Covered (D w) (W w) (B w)) := by
  have r := Term.last (v := v)
  have A := Term.last (v := Bind v)
  have p := simple_pair r.lift.lift.simple (simple_pair A.lift.simple Term.last.simple)
  exact hd.simple.ball (hb.lift.simple.bex (hb.lift.lift.simple.bex
    (p.mem hw.lift.lift.lift.simple)))

theorem unsound_native (h : IsSuccLimit β) (n : Native3 Mem Q)
    {D W : Γ → Obj β} (hd : Term v D) (hw : Term v W) :
    SigmaOne Mem v (fun w => ¬ Sound Q (D w) (W w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have r := Term.last (v := v)
  have A := Term.last (v := Bind v)
  have p := simple_pair r.lift.lift.simple (simple_pair A.lift.simple Term.last.simple)
  have t := A.lift.simple.ball (.mem .last hd.lift.lift.lift.lift)
  apply ((SigmaOne.matrix (p.mem hw.lift.lift.lift.simple)).conj
    ((SigmaOne.matrix t.neg).disj (n.apply A.lift r.lift.lift .last))).ex.ex.ex.congr
  intro w
  simp only [Sound, Extends, not_forall, exists_prop, not_and_or, not_not]

theorem derives_strict (h : IsSuccLimit β) (n : Native3 Mem Q)
    {r : Γ → Obj β} (hr : Simple v r) : SigmaTwo Mem v (fun w => Derives Q (r w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d := (Term.last (v := v)).lift.lift
  have u := (Term.last (v := Bind v)).lift
  have cov := (SigmaOne.matrix (covered_bounded d u .last)).strict
  have ok := (SigmaTwo.rejection (unsound_native h n d u)).congr (fun _ => not_not)
  have hm := (SigmaOne.matrix (hr.lift.lift.lift.mem d.simple)).strict
  exact ((cov.conj ok).conj hm).ex.ex.ex

theorem Checked.row (c : Checked Q D W B) (hr : Mem r D) :
    ∃ A z, Extends A D ∧ ¬ Q A r z := by
  obtain ⟨A, _, z, _, w⟩ := c.1 _ hr
  exact ⟨A, z, c.2 _ _ _ w⟩

theorem empty (h : IsSuccLimit β) :
    Checked Q (ops h).empty (ops h).empty (ops h).empty :=
  ⟨fun _ e => ((ops h).empty_spec _ e).elim,
    fun _ _ _ e => ((ops h).empty_spec _ e).elim⟩

theorem Checked.merge (h : IsSuccLimit β) (s : Checked Q D W B) (t : Checked Q D' W' B') :
    Checked Q ((ops h).union D D') ((ops h).union W W') ((ops h).union B B') := by
  constructor
  · intro r hr
    rcases ((ops h).union_spec _ _ _).mp hr with hr | hr
    · obtain ⟨A, ha, z, hz, w⟩ := s.1 _ hr
      exact ⟨A, ((ops h).union_spec _ _ _).mpr (.inl ha), z,
        ((ops h).union_spec _ _ _).mpr (.inl hz), ((ops h).union_spec _ _ _).mpr (.inl w)⟩
    · obtain ⟨A, ha, z, hz, w⟩ := t.1 _ hr
      exact ⟨A, ((ops h).union_spec _ _ _).mpr (.inr ha), z,
        ((ops h).union_spec _ _ _).mpr (.inr hz), ((ops h).union_spec _ _ _).mpr (.inr w)⟩
  · intro r A z w
    rcases ((ops h).union_spec _ _ _).mp w with w | w
    · obtain ⟨ha, no⟩ := s.2 _ _ _ w
      exact ⟨fun x m => ((ops h).union_spec _ _ _).mpr (.inl (ha x m)), no⟩
    · obtain ⟨ha, no⟩ := t.2 _ _ _ w
      exact ⟨fun x m => ((ops h).union_spec _ _ _).mpr (.inr (ha x m)), no⟩

theorem Checked.append (s : Checked Q D W B) (ok : ∃ z, ¬ Q D r z) : Derives Q r := by
  obtain ⟨z, hz⟩ := ok
  refine ⟨add r D, add (pair r (pair D z)) W, add D (add z B), ⟨?_, ?_⟩,
    mem_add.mpr (.inl rfl)⟩
  · intro x hx
    rcases mem_add.mp hx with rfl | hx
    · exact ⟨D, mem_add.mpr (.inl rfl), z, mem_add.mpr (.inr (mem_add.mpr (.inl rfl))),
        mem_add.mpr (.inl rfl)⟩
    · obtain ⟨A, ha, y, hy, w⟩ := s.1 _ hx
      exact ⟨A, mem_add.mpr (.inr (mem_add.mpr (.inr ha))), y,
        mem_add.mpr (.inr (mem_add.mpr (.inr hy))), mem_add.mpr (.inr w)⟩
  · intro x A y w
    rcases mem_add.mp w with e | w
    · obtain ⟨rfl, he⟩ := pair_eq.mp e
      obtain ⟨rfl, rfl⟩ := pair_eq.mp he
      exact ⟨extends_add _ _, hz⟩
    · obtain ⟨ha, no⟩ := s.2 _ _ _ w
      exact ⟨ha.trans (extends_add _ _), no⟩

end

end OrdinalRecursion.Transcript
