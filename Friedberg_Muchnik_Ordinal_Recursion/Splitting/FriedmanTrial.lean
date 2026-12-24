module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOffers

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {F Y : Obj height.{u} → Prop} {E V : Obj height.{u} → Obj height → Prop}
    {N P Q U W : Obj height.{u}} {g : Ordinal.{u} → Ordinal}

noncomputable def alphabet (N : Obj height.{u}) := words (block N)

noncomputable def arguments (N : Obj height.{u}) :=
  productObj (productObj (alphabet N) (alphabet N)) N

theorem arguments_small (c : Cut alpha N) : (arguments N).val ∈ S alpha := by
  have d := words_small (block_small c)
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit proper.le _).mp c
  exact (S_rudClosed _).prod ((S_rudClosed _).prod d d) ((toZFSet_mem_S alpha_limit).mpr hj)

theorem simple_alphabet {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {p : Γ → Obj height}
    (hp : Simple v p) : Simple v (fun w => alphabet (p w)) :=
  simple_words (Long.simple_product hp (Term.param time).simple)

def Universal (E : Obj height.{u} → Obj height → Prop) (N L P U : Obj height.{u}) :=
  ∀ W, Mem W L → ∀ U', Mem U' (alphabet N) → ∀ Q, Mem Q (alphabet N) → ∀ z, Mem z N →
    Included U U' → Output E U' Q z → Included Q W → Included P W

def Check (T N L P U : Obj height.{u}) :=
  ∀ W, Mem W L → ∀ U', Mem U' (alphabet N) → ∀ Q, Mem Q (alphabet N) → ∀ z, Mem z N →
    Included U U' → Mem (Eval.pair (Eval.pair U' Q) z) T → Included Q W → Included P W

theorem checked {T L : Obj height.{u}} (e : Exact
    (fun r => ¬ ∃ p z, r = Eval.pair p z ∧ E p z) (arguments N) T) :
    Check T N L P U ↔ Universal E N L P U := by
  have t (U' Q z) (a : Mem U' (alphabet N)) (b : Mem Q (alphabet N)) (m : Mem z N) :
      Mem (Eval.pair (Eval.pair U' Q) z) T ↔ Output E U' Q z := by
    rw [e, arguments, and_iff_right (productObj_iff.mpr ⟨_, _, rfl,
      productObj_iff.mpr ⟨_, _, rfl, a, b⟩, m⟩)]
    constructor
    · exact fun no y => no ⟨_, _, rfl, y⟩
    · rintro no ⟨x, y, eq, h⟩
      obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp eq
      exact no h
  exact ⟨fun f _ w _ a _ b _ m d r => f _ w _ a _ b _ m d ((t _ _ _ a b m).mpr r),
    fun f _ w _ a _ b _ m d r => f _ w _ a _ b _ m d ((t _ _ _ a b m).mp r)⟩

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})}
    {t n l p q : Γ → Obj height}

theorem bounded_check (ht : Term v t) (hn : Term v n) (hl : Term v l)
    (hp : Term v p) (hq : Term v q) :
    Bounded Mem v (fun w => Check (t w) (n w) (l w) (p w) (q w)) := by
  have W := (Term.last (v := v)).lift.lift.lift
  have U := (Term.last (v := Bind v)).lift.lift
  have Q := (Term.last (v := Bind (Bind v))).lift
  have y := (Eval.simple_pair (U.simple_pair Q) Term.last.simple).mem ht.lift.lift.lift.lift.simple
  have a := (bounded_included Q.simple W.simple).implies
    (bounded_included hp.lift.lift.lift.lift.simple W.simple)
  have b := (bounded_included hq.lift.lift.lift.lift.simple U.simple).implies (y.implies a)
  have d := simple_alphabet hn.simple
  exact hl.simple.ball (d.lift.ball (d.lift.lift.ball (.ball hn.lift.lift.lift b)))

theorem strict_universal (e : Native2 Mem E) (hn : Term v n) (hl : Term v l)
    (hp : Term v p) (hq : Term v q) : SigmaTwo Mem v
      (fun w => Cut alpha (n w) ∧ Universal E (n w) (l w) (p w) (q w)) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let R := fun (_ r : Obj height.{u}) => ∃ x y, r = Eval.pair x y ∧ E x y
  have r : Native2 Mem R := e.pack_pairs.apply (.coord 1)
  obtain ⟨H, h, spec⟩ := words_trace r false
  let a := zeroObj limit.{u}
  have w := simple_alphabet hn.simple
  have d := Long.simple_product (Long.simple_product w w) hn.simple
  have D := (Term.last (v := v)).lift
  have q := h (.param a) D .last
  have c := bounded_check .last hn.lift.lift hl.lift.lift hp.lift.lift hq.lift.lift
  have p := ((SigmaOne.matrix (Term.last.simple.eq d.lift)).strict.conj
    (q.conj (SigmaOne.matrix c).strict).ex).ex
  apply ((SigmaOne.matrix (Bounded.cut limit proper.le hn)).strict.conj p).congr
  intro b
  apply and_congr_right
  intro cn
  obtain ⟨⟨T, t, _⟩, x⟩ := spec _ (arguments_small cn) a
  constructor
  · rintro ⟨M, u, L, y, m⟩
    change M = arguments (n b) at u
    subst M
    exact (checked ((x L).mp y)).mp m
  · exact fun u => ⟨_, rfl, T, t, (checked ((x T).mp t)).mpr u⟩

structure Family (F : Obj height.{u} → Prop) (V : Obj height → Obj height → Prop) : Prop where
  strict : StrictGraph Mem V
  total : TotalOn omegaOne V
  contains : ∀ i, ∀ a : i < omegaOne, ∀ L, V (idx a) L →
    ∀ W, Exact (fun z => ¬ F z) (block (segment a)) W → Mem W L

def Trial (E V : Obj height.{u} → Obj height → Prop)
    (g : Ordinal.{u} → Ordinal) (P U : Obj height.{u}) :=
  ∃ i j k M N L, Graph omegaOne alephL i M ∧ Graph omegaOne alephL j N ∧
    Graph omegaOne g i k ∧ Included k j ∧ Included i j ∧ V j L ∧ Included U (block M) ∧
      Included P (block N) ∧ Cut alpha N ∧ Universal E N L P U

theorem trial_strict (e : Native2 Mem E) (a : StrictGraph Mem V)
    (b : InternalMap height omegaOne omegaOne g) : StrictGraph Mem (Trial E V g) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let d := coords (α := Obj height.{u}) 2
  have t (k : Fin 2) := (@Term.coord (Obj height.{u}) 2 k).lift.lift.lift.lift.lift.lift
  have i := (Term.last (v := d)).lift.lift.lift.lift.lift
  have j := (Term.last (v := Bind d)).lift.lift.lift.lift
  have k := (Term.last (v := Bind (Bind d))).lift.lift.lift
  have M := (Term.last (v := Bind (Bind (Bind d)))).lift.lift
  have N := (Term.last (v := Bind (Bind (Bind (Bind d))))).lift
  have r := enumeration limit.{u} proper
  have u := bounded_included (t 1).simple (Long.simple_product M.simple (Term.param time).simple)
  have p := bounded_included (t 0).simple (Long.simple_product N.simple (Term.param time).simple)
  have q := strict_universal e N .last (t 0) (t 1)
  have m := (a.apply j .last).conj ((SigmaOne.matrix u).strict.conj
    ((SigmaOne.matrix p).strict.conj q))
  exact ((SigmaOne.matrix (r.bounded i M)).strict.conj
    ((SigmaOne.matrix (r.bounded j N)).strict.conj ((SigmaOne.matrix (b.bounded i k)).strict.conj
      ((SigmaOne.matrix (bounded_included k.simple j.simple)).strict.conj
        ((SigmaOne.matrix (bounded_included i.simple j.simple)).strict.conj m))))).ex.ex.ex.ex.ex.ex

def UseBound (E : Obj height.{u} → Obj height → Prop) (Y F : Obj height → Prop)
    (g : Ordinal.{u} → Ordinal) :=
  InternalMap height omegaOne omegaOne g ∧
    ∀ i, ∀ hi : i < omegaOne, ∀ j, ∀ hj : j < omegaOne, g i ≤ j →
      Use E Y F (segment hi) (segment hj)

theorem trial_sound (a : Family F V) (b : UseBound E Y F g)
    (t : Trial E V g P U) (u : Success Y U) : Success F P := by
  obtain ⟨m, n, k, M, N, L, ⟨i, hi, x, y⟩, ⟨j, hj, p, q⟩, r, le, ij, l, v, w, c, test⟩ := t
  obtain rfl : m = idx hi := Subtype.ext x.symm
  obtain rfl : n = idx hj := Subtype.ext p.symm
  obtain rfl : M = segment hi := Subtype.ext y.symm
  obtain rfl : N = segment hj := Subtype.ext q.symm
  obtain rfl : k = idx (b.1.maps i hi) := r.right_unique ⟨_, hi, rfl, rfl⟩
  have d : g i ≤ j := toZFSet_subset_toZFSet_iff.mp
    (fun _ m => le (objOfMem (y := idx (b.1.maps i hi)) m) m)
  obtain ⟨U', W, Q, z, h, e, s, mz, o⟩ := b.2 i hi j hj d
  have aij : i ≤ j := toZFSet_subset_toZFSet_iff.mp
    (fun _ m => ij (objOfMem (y := idx hi) m) m)
  have k' : Included U' (block (segment hj)) :=
    fun x mx => block_incl (segment_incl hi hj aij) _ ((h x).mp mx).1
  have m' := (mem_words_iff (block_small c)).mpr k'
  have q' := (mem_words_iff (P := Q) (block_small c)).mpr
    (fun x h' => ((e x).mp (s x h')).1)
  have sub := test W (a.contains j hj L l W e) U' m' Q q' z mz
    (fun x mx => (h x).mpr ⟨v _ mx, u.2 x mx⟩) o s
  exact (success_of_exact c e).subset sub

def BadOffer (E : Obj height.{u} → Obj height → Prop) (N L P U : Obj height.{u}) :=
  ∃ W U' Q z, Mem W L ∧ Mem U' (alphabet N) ∧ Mem Q (alphabet N) ∧ Mem z N ∧
    Included U U' ∧ Output E U' Q z ∧ Included Q W ∧ ¬ Included P W

theorem missed (a : Family F V) (b : UseBound E Y F g)
    (e : Native2 Mem E) (no : ¬ Offers (Success F) (Success Y)) :
    ∃ P, Success F P ∧ ∀ i, ∀ hi : i < omegaOne, ∀ j, ∀ hj : j < omegaOne,
      i ≤ j → g i ≤ j → Included P (block (segment hj)) →
      ∀ U L, Success Y U → Included U (block (segment hi)) → V (idx hj) L →
        BadOffer E (segment hj) L P U := by
  have ex : ∃ P, Success F P ∧ ¬ ∃ U, Trial E V g P U ∧ Success Y U := by
    by_contra bad
    exact no ⟨_, trial_strict e a.strict b.1, fun P =>
      ⟨fun t => Classical.byContradiction fun k => bad ⟨P, t, k⟩,
        fun ⟨_, v, r⟩ => trial_sound a b v r⟩⟩
  obtain ⟨P, p, fail⟩ := ex
  refine ⟨P, p, ?_⟩
  intro i hi j hj ij le s U L u t l
  by_contra none
  apply fail
  refine ⟨U, ⟨idx hi, idx hj, idx (b.1.maps i hi), _, _, L, idx_graph hi, idx_graph hj,
    ⟨_, hi, rfl, rfl⟩, fun _ m => toZFSet_subset_toZFSet_iff.mpr le m,
    fun _ m => toZFSet_subset_toZFSet_iff.mpr ij m, l, t, s, segment_cut hj, ?_⟩, u⟩
  exact fun W w U' m Q q z y d r h => Classical.byContradiction fun k =>
    none ⟨W, U', Q, z, w, m, q, y, d, r, h, k⟩

end
end OrdinalRecursion.Splitting.Friedman
