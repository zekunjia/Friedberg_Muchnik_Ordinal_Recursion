module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Stage
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.Recursion
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeStages
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Issue

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d y : Obj β}

structure Engine (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (E : Obj β → Prop) (U : Obj β → Obj β → Prop) where
  family : Family h κ E
  packets : Obj β → Obj β → Obj β → Prop
  releases : Obj β → Obj β → Obj β → Prop
  enumerates : Approximates (fun _ d => E d) packets
  notices : Approximates (fun z x => U (snd z) x) releases

namespace Engine

theorem exists_engine (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (f : Family h κ E) (n : Native2 Mem U) : Nonempty (Engine h l hk E U) := by
  have e : Native2 Mem (fun _ d => E d) := f.native.apply (.coord 1)
  have a : Native2 Mem (fun z x => U (snd z) x) := by
    refine SigmaOne.subst_simple n (f := fun w : Fin 2 → Obj β => ![snd (w 0), w 1]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact simple_snd (Term.coord 0).simple
    · exact (Term.coord 1).simple
  obtain ⟨F, u⟩ := native_stages h e
  obtain ⟨G, v⟩ := native_stages h a
  exact ⟨⟨f, F, G, u, v⟩⟩

variable (D : Engine h l hk E U)

/-- The stage result `V` is a triple of packets seen, live elements and the matching.
Read them with `seen V`, `High.field 1 V` and `High.tripleTail V` respectively. -/
def Next (z t H V : Obj β) : Prop :=
  ∃ P R B M, D.packets z t P ∧ D.releases z t R ∧
    Matching h l (edges h l hk z t H P (nextLive h l hk t H R)) B M ∧
    V = Eval.triple P (nextLive h l hk t H R) M

theorem native : Native4 Mem D.Next := by
  have q := @Term.coord (Obj β) 4
  have p := Term.last (v := coords (α := Obj β) 4)
  have r := Term.last (v := Bind (coords (α := Obj β) 4))
  have b := Term.last (v := Bind (Bind (coords (α := Obj β) 4)))
  have m := Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 4))))
  have Z := (q 0).lift.lift.lift.lift
  have T := (q 1).lift.lift.lift.lift
  have G := (q 2).lift.lift.lift.lift
  have V := (q 3).lift.lift.lift.lift
  have P := p.lift.lift.lift
  have R := r.lift.lift
  have L := simple_nextLive h l hk T G R
  have A := simple_edges h l hk Z T G P L
  have matchBound := bounded_matching h l (.coord (n := 3) 0) (.coord 1) (.coord 2)
  have ok : Bounded Mem (Bind (Bind (Bind (Bind (coords 4)))))
      (fun w => Matching h l
        (edges h l hk (w.1.1.1.1 0) (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.1.2
          (nextLive h l hk (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.2)) w.1.2 w.2) := by
    refine matchBound.subst_simple
      (f := fun w : ((((Fin 4 → Obj β) × Obj β) × Obj β) × Obj β) × Obj β =>
      ![edges h l hk (w.1.1.1.1 0) (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.1.2
          (nextLive h l hk (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.2), w.1.2, w.2]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact A
    · exact b.lift.simple
    · exact m.simple
  have eq := V.simple.eq (Eval.simple_pair P.simple (Eval.simple_pair L m.simple))
  exact ((D.enumerates.native.apply Z T P).conj
    ((D.notices.native.apply Z T R).conj (SigmaOne.matrix (ok.conj eq)))).ex.ex.ex.ex

theorem single : NativeRun.Single D.Next := by
  rintro z t H g V V' ⟨P, R, B, M, e, f, u, rfl⟩ ⟨P', R', B', M', e', f', u', rfl⟩
  obtain rfl := (D.enumerates.total z t g.2.1).unique e e'
  obtain rfl := (D.notices.total z t g.2.1).unique f f'
  rw [(u.unique h l u').2]

theorem total : NativeRun.Total D.Next := by
  intro z t H g
  obtain ⟨P, e, _⟩ := D.enumerates.total z t g.2.1
  obtain ⟨R, r, _⟩ := D.notices.total z t g.2.1
  obtain ⟨B, M, ok⟩ := matching h l (edges h l hk z t H P (nextLive h l hk t H R))
  exact ⟨_, P, R, B, M, e, r, ok, rfl⟩

theorem histories (z : Obj β) : TotalOn (sigmaOneCof β) (Valid D.Next z) :=
  NativeRun.histories h D.native D.single D.total z

theorem values (z : Obj β) : TotalOn (sigmaOneCof β) (Value D.Next z) :=
  NativeRun.values h D.native D.single D.total z

theorem history_native : Native3 Mem (Valid D.Next) := valid_native h D.native

theorem value_native : Native3 Mem (Value D.Next) := NativeRun.value_native h D.native

theorem at_read (g : Valid D.Next z t H) (hs : Mem s t) : Value D.Next z s (read H s) := by
  obtain ⟨_, r, _⟩ := g.2.2 s hs
  rw [read_eq g.1 r]
  exact g.at r

theorem read_at (g : Valid D.Next z t H) (hs : Mem s t) (v : Value D.Next z s V) :
    read H s = V := (D.at_read g hs).unique D.single v

theorem time (v : Value D.Next z t V) : Cut (sigmaOneCof β) t := v.choose_spec.1.2.1

theorem packet_stage (v : Value D.Next z t V) : D.packets z t (seen V) := by
  obtain ⟨_, _, _, _, _, _, e, _, _, rfl⟩ := v
  rwa [seen_state]

theorem seen_event (v : Value D.Next z t V) (m : Mem d (seen V)) : E d :=
  (D.enumerates.exact_union z d).mpr ⟨_, _, D.packet_stage v, m⟩

theorem unpack (v : Value D.Next z t V) :
    ∃ H R B, Valid D.Next z t H ∧ D.releases z t R ∧ High.field 1 V = nextLive h l hk t H R ∧
      Matching h l (edges h l hk z t H (seen V) (High.field 1 V)) B (High.tripleTail V) := by
  obtain ⟨H, g, P, R, B, M, _, r, m, rfl⟩ := v
  exact ⟨H, R, B, g, r, live_state _ _ _, by rw [seen_state, live_state, chosen_state]; exact m⟩

end Engine

end

end OrdinalRecursion.Issue
