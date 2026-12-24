module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongQueries
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongProgramsSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongTrace

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z u w a : Γ → Obj β}

namespace Chart
variable (d : Chart h l)

variable (F : Tests h) (E : Obj β → Obj β → Prop)

def Tables (z G f : Obj β) :=
  Trace (d.Cast E) G (Long.Box 2 (size f)) (votes f) ∧
  Trace (d.Standing E) G (Long.Box 1 (size f)) (held f) ∧
  Trace d.Clear (shown f) (Long.Box 2 (size f)) (check f) ∧
  Trace (d.Failed F) (triple z G f) (Long.Box 2 (size f)) (bad f) ∧
  Trace (d.Tiny F) (pair z f) (Long.Box 6 (size f)) (narrow f)

def Instruction (z n G B : Obj β) :=
  ∃ U, d.D.At n U (shown (snd B)) ∧ now (snd B) = n ∧ size (snd B) = span h l U ∧
    d.Tables F E z G (snd B) ∧ B = launch h l (snd B)

variable {E}

theorem tables_strict (e : Presentation E) (m : Simple v x) (g : Simple v y) (f : Simple v z) :
    SigmaTwo Mem v (fun w => d.Tables F E (x w) (y w) (z w)) :=
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  (trace_strict h l (d.cast_native e) g (Long.simple_box 2 (ss f)) (sv f)).conj
    ((trace_strict h l (d.standing_native e) g (Long.simple_box 1 (ss f)) (sh f)).conj
      ((trace_strict h l d.clear_native (st f) (Long.simple_box 2 (ss f)) (sq f)).conj
        ((trace_strict h l (d.failed_native F) (simple_triple m g f)
          (Long.simple_box 2 (ss f)) (sd f)).conj
          (trace_strict h l (d.tiny_native F) (simple_pair m f)
            (Long.simple_box 6 (ss f)) (sw f)))))

theorem strict (e : Presentation E) : Strict4 Mem (d.Instruction F E) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.simple
  have f := simple_snd (c 3)
  have p := d.D.test.on_simple (c 1) Term.last.simple (st f)
  have u := (ss f).eq (simple_span h l Term.last.simple)
  have b := (c 3).eq (simple_pair (simple_boxBound h l 3 (ss f)) f)
  exact (p.conj ((SigmaOne.matrix ((sn f).eq (c 1))).strict.conj
    ((SigmaOne.matrix u).strict.conj ((d.tables_strict F e (c 0) (c 2) f).conj
      (SigmaOne.matrix b).strict)))).ex

theorem total (e : Presentation E) (a : StrictCofinalityIndex β) (z G : Obj β) :
    ∃ B, d.Instruction F E z (obj h a) G B := by
  let S := d.D.bound l a
  let T := d.D.table a
  let n := obj h a
  have c (i : ℕ) : Small (Long.Box i S) := short_box h (d.D.small l a)
  obtain ⟨V,v⟩ := trace_total h (d.cast_native e) G (c 2)
  obtain ⟨H,m⟩ := trace_total h (d.standing_native e) G (c 1)
  obtain ⟨Q,q⟩ := trace_total h d.clear_native T (c 2)
  let g := packet n S T Q Q Q V H
  obtain ⟨D,t⟩ := trace_total h (d.failed_native F) (triple z G g) (c 2)
  obtain ⟨N,u⟩ := trace_total h (d.tiny_native F) (pair z g) (c 6)
  let f := packet n S T D Q N V H
  have y : d.Tables F E z G f := by
    simp only [Trace, Failed, Tiny, third, g, now, shown, votes, packet, triple,
      fst_pair,snd_pair] at t u
    simp only [Tables,Trace, Failed, Tiny, third, f, now, shown, size, votes, held,
      bad, check, narrow, packet, triple, fst_pair, snd_pair]
    exact ⟨v,m,q,t,u⟩
  refine ⟨launch h l f,d.D.cut a,?_,?_,?_,?_,?_⟩
  · simp only [launch,snd_pair,shown,f,packet,fst_pair]
    exact (d.D.at_iff a _ _).mpr ⟨rfl,rfl⟩
  · simp only [launch,snd_pair,now,f,packet,fst_pair,n]
  · simp only [launch,snd_pair,size,f,packet,fst_pair,S,Display.bound]
  · rwa [launch,snd_pair]
  · simp only [launch,snd_pair]

variable {F} {z G B : Obj β} {a : StrictCofinalityIndex β}

theorem inspect (t : d.Instruction F E z (obj h a) G B) :
    now (snd B) = obj h a ∧ size (snd B) = d.D.bound l a ∧ shown (snd B) = d.D.table a ∧
      d.Tables F E z G (snd B) ∧ B = launch h l (snd B) := by
  obtain ⟨U,p,u,v,s,e⟩ := t
  obtain ⟨rfl,k⟩ := (d.D.at_iff a _ _).mp p
  exact ⟨u,v,k,s,e⟩

theorem prepared (t : d.Instruction F E z (obj h a) G B) : Batch.Prepared B := by
  obtain ⟨_,q,_,_,e⟩ := d.inspect t
  have c : Cut (Batch.width β) (size (snd B)) := q.symm ▸ d.D.width l a
  have m := boxBound_ok h l 3 c
  rw [e]
  simp only [Batch.Prepared,launch,fst_pair,snd_pair,true_and,m]

end Chart

end OrdinalRecursion.Splitting.LowLong
