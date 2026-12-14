module

public import Friedberg_Muchnik_Ordinal_Recursion.PairWide
public import Friedberg_Muchnik_Ordinal_Recursion.NativeStages
public import Friedberg_Muchnik_Ordinal_Recursion.HighObjects
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Issue

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {x y t p a : Γ → Obj β} {d e g q r H s V : Obj β}

noncomputable def packet (k m C i W Q : Obj β) : Obj β :=
  Eval.pair k (Eval.pair m (Eval.pair C (Eval.pair i (Eval.pair W Q))))

noncomputable def key (d : Obj β) := field 0 d
noncomputable def count (d : Obj β) := field 1 d
noncomputable def bound (d : Obj β) := field 2 d
noncomputable def side (d : Obj β) := field 3 d
noncomputable def request (d : Obj β) := field 4 d
noncomputable def token (d : Obj β) := snd (snd (snd (snd (snd d))))

theorem simple_token (hx : Simple v x) : Simple v (fun w => token (x w)) :=
  simple_snd (simple_snd (simple_snd (simple_snd (simple_snd hx))))

theorem fields (k m C i W Q : Obj β) :
    key (packet k m C i W Q) = k ∧ count (packet k m C i W Q) = m ∧
    bound (packet k m C i W Q) = C ∧ side (packet k m C i W Q) = i ∧
    request (packet k m C i W Q) = W ∧ token (packet k m C i W Q) = Q := by
  simp only [key, count, bound, side, request, token, packet, field, fst_pair, snd_pair, and_self]

noncomputable def notice (Q y t : Obj β) : Obj β := Eval.pair Q (Eval.pair y t)

def Rank (d q : Obj β) : Prop :=
  ∃ u, Mem u (count d) ∧ Reads (projectum β) q (key d) u

structure Family (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Prop) : Prop where
  native : Native1 Mem E
  unique : ∀ d e, E d → E e → key d = key e → d = e
  key_lt : ∀ d, E d → Cut (projectum β) (key d)
  count_lt : ∀ d, E d → Cut (projectum β) (count d)
  count_pos : ∀ d, E d → Mem (zeroObj h) (count d)
  valid : ∀ d, E d → ∀ y, Mem y (request d) → Domain h κ y
  cardinal : ∀ d, E d → ∃ χ, ∃ hc : χ < projectum β, MCardinal β χ ∧
    IsSuccLimit χ ∧ bound d = point h (hc.trans_le (projectum_le h))
  positions : ∀ d, E d → ∀ q, Rank d q → Mem q (bound d)

variable {h : IsSuccLimit β} {E : Obj β → Prop}

theorem Family.same (f : Family h κ E) (hd : E d) (he : E e)
    (g : Rank d q) (i : Rank e q) : d = e := by
  obtain ⟨_, _, u⟩ := g
  obtain ⟨_, _, t⟩ := i
  exact f.unique _ _ hd he (u.determines t).1

theorem Family.position (f : Family h κ E) (hd : E d) (u : Obj β)
    (hu : Mem u (count d)) : ∃ q, Reads (projectum β) q (key d) u := by
  have hp := projectum_le h
  have hz := (isOrdinal_toZFSet _).isTransitive.mem_trans hu (f.count_lt d hd)
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hp u).mp hz
  obtain ⟨j, hj, eq⟩ := (cut_iff h hp _).mp (f.key_lt d hd)
  rw [eq]
  have ht := code_lt_projectum h hj hi
  exact ⟨point h (ht.trans_le hp), (reads_point h _ _ _).mpr ⟨ht, rfl⟩⟩

theorem Rank.lt (g : Rank d q) : Cut (projectum β) q := by
  obtain ⟨_, _, i, hi, en, _⟩ := g
  exact mem_toZFSet_iff.mpr ⟨i, hi, en⟩

theorem bounded_rank (h : IsSuccLimit β) (l : CofBelow β) (hx : Simple v x) (hy : Term v y) :
    Bounded Mem v (fun w => Rank (x w) (y w)) := by
  have d := @Term.coord (Obj β) 3
  have read := bounded_reads h (l.proper h) (d 0) (d 1) (d 2)
  refine (simple_field 1 hx).bex (read.subst_simple
    (f := fun w : Γ × Obj β => ![y w.1, key (x w.1), w.2]) ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy.lift.simple
  · exact simple_field 0 hx.lift
  · exact Term.last.simple

def readCode : RudExpr 2 := .overPairs (.var 0) (.ifEq (.var 1) (.var 3) (.var 0))

noncomputable def read (H s : Obj β) : Obj β := readCode.evalObj ![H, s]

theorem simple_read (hx : Simple v x) (hy : Simple v y) :
    Simple v (fun w => read (x w) (y w)) := Eval.simple_binary _ hx hy

theorem read_eq (g : NativeRun.Shape r H) (e : RowAt H s V) : read H s = V := by
  apply Subtype.ext
  ext z
  simp only [read, readCode, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.mem_ifEq,
    RudExpr.eval]
  constructor
  · rintro ⟨a, b, m, eq, hz⟩
    change a = s.val at eq
    subst a
    have u := RudExpr.pair_components m
    have hb := (S_transitive β).mem_trans u.2
      ((S_rudClosed β).sUnion ((S_rudClosed β).sUnion H.property))
    have row : RowAt H s ⟨b, hb⟩ := by unfold RowAt Mem; rw [orderedObj_val]; exact m
    obtain eq := g.unique row e
    change z ∈ (⟨b, hb⟩ : Obj β).val at hz
    rw [eq] at hz
    exact hz
  · intro hz
    exact ⟨s.val, V.val, by unfold RowAt Mem at e; rwa [orderedObj_val] at e, rfl, hz⟩

noncomputable def state (P L M : Obj β) : Obj β := Eval.pair P (Eval.pair L M)
noncomputable def seen (V : Obj β) := fst V
noncomputable def live (V : Obj β) := fst (snd V)
noncomputable def chosen (V : Obj β) := snd (snd V)

theorem seen_state (P L M : Obj β) : seen (state P L M) = P := fst_pair _ _
theorem live_state (P L M : Obj β) : live (state P L M) = L := by
  rw [live, state, snd_pair, fst_pair]
theorem chosen_state (P L M : Obj β) : chosen (state P L M) = M := by
  rw [chosen, state, snd_pair, snd_pair]

def Fresh (t H P d : Obj β) : Prop :=
  Mem d P ∧ ∀ s, Mem s t → ¬Mem d (seen (read H s))

theorem bounded_fresh (ht : Term v t) (hx : Simple v x) (hp : Simple v p) (hy : Term v y) :
    Bounded Mem v (fun w => Fresh (t w) (x w) (p w) (y w)) :=
  (hp.mem_term hy).conj (.ball ht
    ((simple_fst (simple_read hx.lift Term.last.simple)).mem_term hy.lift).neg)

end

end OrdinalRecursion.Issue
