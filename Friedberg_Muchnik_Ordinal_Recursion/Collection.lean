module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenHistory
public import Friedberg_Muchnik_Ordinal_Recursion.Evaluation
public import Friedberg_Muchnik_Ordinal_Recursion.Minima
public import Friedberg_Muchnik_Ordinal_Recursion.Witness

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ ν : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}

noncomputable def fine (h : IsSuccLimit β) (a : ν < β) : Obj β :=
  ⟨C ν, (C_mem_S h).2 a⟩

theorem mem_fine (h : IsSuccLimit β) (x : Obj β) :
    ∃ (ν : Ordinal) (a : ν < β), Mem x (fine h a) := by
  obtain ⟨x, m⟩ := x
  rw [S_eq_iUnion_C h, mem_iUnion] at m
  obtain ⟨i, hi⟩ := m
  exact ⟨i, i.property, hi⟩

def Matrix (Q : Obj β → Obj β → Prop) : Prop :=
  Bounded Mem (coords 2) (fun w => Q (w 0) (w 1))

theorem Matrix.apply {Q : Obj β → Obj β → Prop} (p : Matrix Q) {x y : Γ → Obj β}
    (a : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => Q (x w) (y w)) := by
  refine Bounded.subst_simple p (f := fun w => ![x w, y w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact a
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact b

namespace CollectionProof

noncomputable def readRow (G i : Obj β) : Obj β :=
  StageCheck.rowCode.{u}.evalObj ![G, i]

theorem readRow_val (G i : Obj β) :
    (readRow G i).val = StageCheck.row G.val i.val := by
  have eq : (fun k => (![G, i] k).val) = ![G.val, i.val] := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  exact congrArg StageCheck.rowCode.{u}.eval eq

theorem readRow_eq (h : IsSuccLimit β) {i j : Ordinal.{u}} (b : j < β)
    (a : i ≤ j) {G : Obj β} (g : G.val = stageHistory j) :
    readRow G (point h (a.trans_lt b)) = fine h (a.trans_lt b) := by
  apply Subtype.ext
  rw [readRow_val, g]
  exact StageCheck.row_stageHistory a

variable {Q : Obj β → Obj β → Prop}

def First (Q : Obj β → Obj β → Prop) (x j : Obj β) : Prop :=
  ∃ G, Hist G j ∧ Q x (readRow G j) ∧ ∀ i, Mem i j → ¬ Q x (readRow G i)

theorem first_native (b : Matrix Q) : Native2 Mem (First Q) := by
  have x := (@Term.coord (Obj β) 2 0).lift
  have j := (@Term.coord (Obj β) 2 1).lift
  have G := Term.last (v := coords (α := Obj β) 2)
  have now := b.apply x.simple (Eval.simple_binary StageCheck.rowCode G.simple j.simple)
  have prev := b.apply x.lift.simple
    (Eval.simple_binary StageCheck.rowCode G.lift.simple Term.last.simple)
  exact (SigmaOne.matrix ((Bounded.hist G j).conj (now.conj (.ball j prev.neg)))).ex

theorem first_iff (h : IsSuccLimit β) (x j : Obj β) :
    First Q x j ↔ ∃ (k : Ordinal) (bk : k < β), j = point h bk ∧ Q x (fine h bk) ∧
      ∀ i (bi : i < k), ¬ Q x (fine h (bi.trans bk)) := by
  constructor
  · rintro ⟨G, g, now, prev⟩
    obtain ⟨k, bk, rfl⟩ := (cut_iff h le_rfl j).1 ((cut_top h j).2 g.1)
    have eq : G.val = stageHistory k := StageCheck.replay_iff.1 g.2
    rw [readRow_eq h bk le_rfl eq] at now
    refine ⟨k, bk, rfl, now, ?_⟩
    intro i bi
    have t := prev (point h (bi.trans bk)) ((point_mem h _ _).2 bi)
    rw [readRow_eq h bk bi.le eq] at t
    exact t
  · rintro ⟨k, bk, rfl, now, prev⟩
    let G : Obj β := ⟨stageHistory k, stageHistory_mem_S h bk⟩
    have eq : G.val = stageHistory k := rfl
    refine ⟨G, ⟨(cut_top h _).1 ((cut_point h bk).2 bk),
      StageCheck.replay_iff.2 eq⟩, ?_, ?_⟩
    · rw [readRow_eq h bk le_rfl eq]
      exact now
    · intro y hy
      obtain ⟨i, bi, rfl⟩ := (cut_iff h bk.le y).1 hy
      rw [readRow_eq h bk bi.le eq]
      exact prev i bi

theorem least_stage_map (h : IsSuccLimit β) (hd : δ ≤ β) (b : Matrix Q)
    (tot : ∀ i (hi : i < δ), ∃ (j : Ordinal) (bj : j < β), Q (point h (hi.trans_le hd)) (fine h bj)) :
    ∃ f, NativeMap β δ β f ∧ ∀ i (hi : i < δ),
      ∃ bj : f i < β, Q (point h (hi.trans_le hd)) (fine h bj) := by
  let hits := fun i : Ordinal.{u} => {j : Ordinal.{u} | ∃ (hi : i < δ) (bj : j < β),
    Q (point h (hi.trans_le hd)) (fine h bj)}
  let f := fun i => sInf (hits i)
  have good (i) (hi : i < δ) : ∃ bj : f i < β, Q (point h (hi.trans_le hd)) (fine h bj) := by
    obtain ⟨j, bj, ok⟩ := tot i hi
    obtain ⟨_, bk, p⟩ := csInf_mem (s := hits i) ⟨j, hi, bj, ok⟩
    exact ⟨bk, p⟩
  have least (i) (hi : i < δ) (j) (bj : j < β)
      (p : Q (point h (hi.trans_le hd)) (fine h bj)) : f i ≤ j :=
    csInf_le (s := hits i) ⟨0, fun _ _ => zero_le⟩ ⟨hi, bj, p⟩
  refine ⟨f, ⟨hd, le_rfl, fun i hi => (good i hi).choose, ?_⟩, good⟩
  have a := Bounded.cut h hd (@Term.coord (Obj β) 2 0)
  refine ((SigmaOne.matrix a).conj (first_native b)).congr ?_
  intro w
  constructor
  · rintro ⟨ci, first⟩
    obtain ⟨i, hi, e⟩ := (cut_iff h hd (w 0)).1 ci
    obtain ⟨j, bj, ej, now, prev⟩ := (first_iff h _ _).1 first
    rw [e] at now prev
    obtain ⟨bf, pf⟩ := good i hi
    have eq := (least i hi j bj now).eq_or_lt.resolve_right (fun lt => prev _ lt pf)
    exact ⟨i, hi, congrArg Subtype.val e.symm, by rw [eq, ej]; rfl⟩
  · rintro ⟨i, hi, e, t⟩
    obtain ⟨bf, pf⟩ := good i hi
    have a : w 0 = point h (hi.trans_le hd) := Subtype.ext e.symm
    rw [a]
    exact ⟨(cut_point h _).2 hi, (first_iff h _ _).2 ⟨f i, bf, Subtype.ext t.symm, pf,
      fun j bj p => (not_le_of_gt bj) (least i hi j (bj.trans bf) p)⟩⟩

end CollectionProof

end OrdinalRecursion
