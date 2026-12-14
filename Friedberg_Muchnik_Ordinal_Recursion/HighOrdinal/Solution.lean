module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Protection

@[expose] public section

namespace OrdinalRecursion

open Ordinal

universe u

namespace HighOrdinal

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p} {i : Bool} {e d : Obj β}

def Correct (hp : Checked p) (i : Bool) (e : Obj β) : Prop :=
  ∀ x, ¬ Output hp i x ↔ ∃ U V w,
    p ![e, x, U, V, w] ∧ H Mem (Output hp (!i)) U V

theorem Correct.expired (c : Correct hp i e) (N : CofinalityIndex β) :
    ∃ n, ∀ m ≥ n, ∀ d, Mem d (run hp N) → IsTest d → High.field 1 d = e → side d = i →
      ¬ Negative (run hp m) d := by
  obtain ⟨j, a, b⟩ := level_with_zero (run hp N)
  obtain ⟨n, t⟩ := settles hp (level j) (!i)
  refine ⟨n, fun m hm d hd test he hi h => ?_⟩
  subst i
  subst e
  obtain ⟨s, _, g⟩ := previous hd
  have trans := level_trans (β := β) j
  have md : Mem d (level j) := trans.mem_trans hd a
  have mv : Mem (High.field 5 d) (level j) := field_in trans b md 5
  exact (c (witness d)).2
    ⟨_, _, _, (g.test test).2.1, fun x hx => ⟨s, (g.test test).2.2.1 x hx⟩,
      fun x hx u => h x hx (t m hm x (trans.mem_trans hx mv) u)⟩ (g.output test)

theorem Quiet.omits {N k : CofinalityIndex β} {z : Obj β} (q : Quiet hp k N)
    (freshInput : ∀ d, Mem d (run hp N) → witness d ≠ Eval.leftTriple (number k) e z) :
    ¬ Output hp i (Eval.leftTriple (number k) e z) := by
  rintro ⟨n, d, hd, _, _, hw⟩
  have hke : High.field 0 d = number k := (Eval.pair_eq.mp (Eval.pair_eq.mp hw).1).1
  have t : place d = k := by rw [place, hke, index_number]
  exact freshInput d (q.earlier hd t.le) hw

theorem no_correct (hp : Checked p) (i : Bool) (e : Obj β) : ¬ Correct hp i e := by
  intro c
  obtain ⟨k, hk, a, b, j, t, M, hv⟩ := enrollment i zero e
  obtain ⟨N, q⟩ := stabilization hp k hk
  obtain ⟨z, hz⟩ := fresh (run hp N) (number k) e
  have absent := q.omits (i := i) (e := e) (z := z) (fun d hd => (hz d hd).1)
  obtain ⟨U, V, w, h, hU, hV⟩ := (c _).1 absent
  let r := ticket k i e z U V w a b zero j t
  obtain ⟨kr, er, ir, xr, ur, vr, wr, _, _, tr, _⟩ := ticket_fields k i e z U V w a b zero j t
  have rank : place r = k := by
    unfold place
    dsimp only [r]
    rw [kr, index_number]
  obtain ⟨J, hj⟩ := level_cover r
  obtain ⟨l, hl⟩ := settles hp U (!i)
  obtain ⟨s, hs⟩ := c.expired N
  let m := max N (max M (max J (max l s)))
  obtain ⟨hn, he, hm, hu, ho⟩ := (show N ≤ m ∧ M ≤ m ∧ J ≤ m ∧ l ≤ m ∧ s ≤ m by
    simpa only [max_le_iff] using (le_refl (max N (max M (max J (max l s))))))
  have valid : Valid (level m) r := hv m he _ _ _ _
  have ready : Ready p (level m) (run hp m) r := by
    refine ⟨valid, .inl ⟨tr, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only [r]
      rwa [er, xr, ur, vr, wr]
    · unfold Positive
      dsimp only [r]
      rw [ur, ir]
      exact fun x hx => hl m hu x hx (hU x hx)
    · unfold Negative
      dsimp only [r]
      rw [vr, ir]
      exact fun x hx t => hV x hx ⟨m, t⟩
    · intro d hd gt
      obtain ⟨_, _, g⟩ := previous hd
      have lt := (higher_iff g.valid valid).1 gt
      rw [rank] at lt
      have old := q.earlier hd lt.le
      dsimp only [r]
      rw [xr]
      exact (hz d old).2
    · intro d hd eq
      have old := q.earlier hd (eq.place_eq.trans rank).le
      obtain ⟨_, _, g⟩ := previous hd
      obtain ⟨u, v⟩ := g.valid.identifies valid eq.2
      have a := (g.valid.fixed valid eq.1).1
      exact hs m ho d old (u.trans tr) (v.trans er) (a.trans ir)
  obtain ⟨d, g, le⟩ := winner (level_mono hm hj) ready
  exact (le.trans rank.le).not_gt (q m hn d g)

theorem matrix_exists : ∃ p : Predicate β, Checked p ∧
    ∀ E : Obj β → Obj β → Obj β → Prop, Native3 Mem E →
      ∃ e, ∀ x U V, E x U V ↔ ∃ w, p ![e, x, U, V, w] := by
  have spec := codedTable_spec (limit (β := β))
  have t : Native4 Mem (fun e x U V => codedTable (limit (β := β)) e x zero U V) :=
    spec.1.apply (.coord 0) (.coord 1) (.param zero) (.coord 2) (.coord 3)
  obtain ⟨p, hp, g⟩ := t.packed limit
  refine ⟨p, hp, fun E n => ?_⟩
  obtain ⟨e, he⟩ := spec.2 (fun x _ U V => E x U V)
    (n.apply (.coord 0) (.coord 2) (.coord 3))
  exact ⟨e, fun x U V => (he x zero U V).trans (g e x U V)⟩

end HighOrdinal

variable {β : Ordinal.{u}}

theorem no_negative_tests_high (h : Order.IsSuccLimit β) (hc : projectum β ≤ sigmaOneCof β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) := by
  let _ : HighOrdinal.Balanced β := ⟨h, hc⟩
  obtain ⟨p, hp, spec⟩ := HighOrdinal.matrix_exists (β := β)
  refine ⟨HighOrdinal.Output hp, HighOrdinal.output_native hp, fun i t => ?_⟩
  obtain ⟨E, n, g⟩ := t
  obtain ⟨e, he⟩ := spec E n
  apply HighOrdinal.no_correct hp i e
  intro x
  refine (g x).trans ?_
  constructor
  · rintro ⟨U, V, a, b⟩
    obtain ⟨w, hw⟩ := (he x U V).1 a
    exact ⟨U, V, w, hw, b⟩
  · rintro ⟨U, V, w, a, b⟩
    exact ⟨U, V, (he x U V).2 ⟨w, a⟩, b⟩

theorem incomparable_high (h : Order.IsSuccLimit β) (hc : projectum β ≤ sigmaOneCof β) :
    IncomparableAt β := by
  obtain ⟨A, a, g⟩ := no_negative_tests_high h hc
  exact ⟨A, a, fun i E => g i (E.weak (ops h)).2⟩

end OrdinalRecursion

end
