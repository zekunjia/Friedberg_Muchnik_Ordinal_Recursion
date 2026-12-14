module

public import Friedberg_Muchnik_Ordinal_Recursion.LongBox
public import Friedberg_Muchnik_Ordinal_Recursion.LongSelect
public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchDisplay

@[expose] public section

namespace OrdinalRecursion.Long.Support
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : Single.LiveMap β} {O : Batch.Omissions β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u+1)} {v : Scope Γ (Obj β)}

variable (d : Displays h) (l : CofBelow β)
  {z H i D q k U V w x a : Obj β}

noncomputable def args (D z H i : Obj β) := Eval.pair D (trip z H i)

def Conflict (O : Batch.Omissions β) (a q : Obj β) :=
  ∃ X x, d.Read l (fst a) q X ∧ Mem x (fst X) ∧
    (¬Cut (projectum β) x ∨ O (fst (snd a)) (fst (snd (snd a))) (snd (snd (snd a))) x)

def HasRank (a u : Obj β) :=
  ∃ X x, d.Read l (fst a) (fst u) X ∧
    OrderType.Index (Batch.clip h l (fst (snd X))) x (snd u)

def Removed (O : Batch.Omissions β) (a u : Obj β) :=
  ∃ X x, d.Read l (fst a) (fst u) X ∧
    OrderType.Index (Batch.clip h l (fst (snd X))) x (snd u) ∧
      O (fst (snd a)) (fst (snd (snd a))) (snd (snd (snd a))) x

theorem conflict_native (env : Batch.Environment h l L O) :
    Native2 Mem (Conflict d l O) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have a := (@Term.coord (Obj β) 2 0).lift.lift.simple
  have b := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have c := simple_snd a
  have e := env.native.on_simple (simple_fst c) (simple_fst (simple_snd c))
    (simple_snd (simple_snd c)) Term.last.simple
  have g := d.simple_read l (simple_fst a) (Term.coord 1).lift.lift.simple b
  have t := Bounded.cut h (projectum_le h) (Term.last (v := Bind (coords 2)))
  exact (g.conj ((SigmaOne.matrix (Term.last.simple.mem (simple_fst b))).conj
    ((SigmaOne.matrix t.neg).disj e))).ex.ex

theorem rank_native : Native2 Mem (HasRank d l) := by
  have a := (@Term.coord (Obj β) 2 0).lift.lift.simple
  have u := (@Term.coord (Obj β) 2 1).lift.lift.simple
  have b := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have g := d.simple_read l (simple_fst a) (simple_fst u) b
  have s := (simple_fst (simple_snd b)).meet (Term.param (point h (l.proper h))).simple
  exact (g.conj (.matrix (Simple.index h l s Term.last.simple (simple_snd u)))).ex.ex

theorem removed_native (env : Batch.Environment h l L O) :
    Native2 Mem (Removed d l O) := by
  have a := (@Term.coord (Obj β) 2 0).lift.lift.simple
  have u := (@Term.coord (Obj β) 2 1).lift.lift.simple
  have b := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have g := d.simple_read l (simple_fst a) (simple_fst u) b
  have s := (simple_fst (simple_snd b)).meet (Term.param (point h (l.proper h))).simple
  have c := simple_snd a
  have e := env.native.on_simple (simple_fst c) (simple_fst (simple_snd c))
    (simple_snd (simple_snd c)) Term.last.simple
  exact (g.conj ((SigmaOne.matrix (Simple.index h l s Term.last.simple (simple_snd u))).conj e)).ex.ex

theorem conflict_iff (p : d.ReadTriple l D q U V w) :
    ¬Conflict d l O (args D z H i) q ↔ ∀ x, Mem x U → Cut (projectum β) x ∧ ¬O z H i x := by
  simp only [Conflict, args, trip, fst_pair, snd_pair]
  constructor
  · intro no x m
    have a : Mem x (fst (trip U V w)) := by rwa [trip, fst_pair]
    exact ⟨Classical.byContradiction fun e => no ⟨_, _, p, a, .inl e⟩, fun e => no ⟨_, _, p, a, .inr e⟩⟩
  · rintro g ⟨X, x, e, m, f⟩
    have eq : X = trip U V w := d.read_unique l e p
    rw [eq, trip, fst_pair] at m
    exact f.elim (fun v => v (g _ m).1) (g _ m).2

theorem ranked (p : d.Read l (fst a) q x) :
    HasRank d l a (Eval.pair q k) ↔
      ∃ y, OrderType.Index (Batch.clip h l (fst (snd x))) y k := by
  simp only [HasRank, fst_pair, snd_pair]
  constructor
  · rintro ⟨X, y, g, e⟩
    exact ⟨_, d.read_unique l g p ▸ e⟩
  · rintro ⟨y, e⟩
    exact ⟨_, _, p, e⟩

theorem removed_iff (p : d.Read l D q x) {y : Obj β}
    (g : OrderType.Index (Batch.clip h l (fst (snd x))) y k) :
    Removed d l O (args D z H i) (Eval.pair q k) ↔ O z H i y := by
  simp only [Removed, args, trip, fst_pair, snd_pair]
  constructor
  · rintro ⟨X, y', e, r, f⟩
    obtain rfl := d.read_unique l e p
    exact r.injective h l g ▸ f
  · exact fun e => ⟨_, _, p, g, e⟩

end OrdinalRecursion.Long.Support
