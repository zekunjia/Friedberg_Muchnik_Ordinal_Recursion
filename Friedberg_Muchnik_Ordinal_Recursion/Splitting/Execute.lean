module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.AvoidBatch
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ActionTimes
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order High Eval NativeRun

universe u
variable {β μ : Ordinal.{u}}

structure Execution (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (a b o : Obj β → Obj β) where
  H : Obj β → Obj β
  Y : Obj β → Obj β
  native : Native2 Mem (fun s P => Cut β s ∧ Y s = P)
  history : ∀ s, Cut β s → ∀ p, Mem p (H s) ↔ ∃ t, Mem t s ∧ p = Eval.pair t (Y t)
  step : ∀ s, Cut β s → Step h μ R a b o s (H s) (Y s)

namespace Execution

variable {h : IsSuccLimit β} {R : ObjRel3 β} {a b o : Obj β → Obj β}
    {A : Obj β → Prop} {F : ObjRel4 β} {i j : Bool} {u e s t N V x l : Obj β}

theorem make (hc : sigmaOneCof β = β) (f : HasSteps h μ R a b o F) :
    Nonempty (Execution h μ R a b o) := by
  classical
  obtain ⟨n, one, tot, step⟩ := f
  let z := (ops h).empty
  have ex (s) (cs : Cut β s) := (values h n one tot z s (widen hc.ge cs)).exists
  let Y := fun s => if cs : Cut β s then (ex s cs).choose else z
  have val (s) (cs : Cut β s) : Value F z s (Y s) := by
    rw [show Y s = (ex s cs).choose from dite_eq_left cs]
    exact (ex s cs).choose_spec
  let H := fun s => if cs : Cut β s then (val s cs).choose else z
  have hist (s) (cs : Cut β s) : Valid F z s (H s) ∧ F z s (H s) (Y s) := by
    rw [show H s = (val s cs).choose from dite_eq_left cs]
    exact (val s cs).choose_spec
  refine ⟨H, Y, ?_, ?_, fun s cs => step s _ _ (hist s cs).2⟩
  · refine ((value_native h n).apply (.param z) (.coord 0) (.coord 1)).congr ?_
    intro w
    constructor
    · intro k
      have cs := widen hc.le k.choose_spec.1.2.1
      exact ⟨cs, (val _ cs).unique one k⟩
    · exact fun ⟨cs, eq⟩ => eq ▸ val _ cs
  · intro s cs p
    rw [(hist s cs).1.exact one p]
    constructor
    · rintro ⟨t, ts, T, k, rfl⟩
      exact ⟨t, ts, by rw [k.unique one (val t (cs.of_mem ts))]⟩
    · exact fun ⟨t, ts, eq⟩ => ⟨t, ts, _, val t (cs.of_mem ts), eq⟩

theorem encode_ne (h : IsSuccLimit β) (i : Bool) (u T : Obj β) :
    encode h i u T ≠ (ops h).empty := by
  intro eq
  have m : ({(boolObj h i).val} : ZFSet) ∈ (encode h i u T).val := by
    simp [encode, triple, Eval.pair, ZFSet.pair]
  rw [eq] at m
  exact ZFSet.notMem_empty _ m

theorem bit (h : IsSuccLimit β) (i j : Bool) : boolObj h i = boolObj h j ↔ i = j := by
  cases i <;> cases j <;> simp [boolObj, zero_ne_one h, (zero_ne_one h).symm]

variable (g : Execution h μ R a b o)

noncomputable def y (i : Bool) (s : Obj β) := batch i (g.Y s)
def X (i : Bool) (x : Obj β) := ∃ s, Cut β s ∧ Mem x (g.y i s)
def r (i : Bool) (u e s N V : Obj β) :=
  Cut β s ∧ action (g.Y s) = encode h i u (Eval.triple e N V)

theorem previous (cs : Cut β s) :
    Previous i (g.H s) x ↔ ∃ t, Mem t s ∧ Mem x (g.y i t) := by
  constructor
  · rintro ⟨p, hp, m⟩
    obtain ⟨t, ts, rfl⟩ := (g.history s cs p).1 hp
    rw [snd_pair] at m
    exact ⟨_, ts, m⟩
  · rintro ⟨t, ts, m⟩
    exact ⟨_, (g.history s cs _).2 ⟨_, ts, rfl⟩, by rw [snd_pair]; exact m⟩

theorem record (op : Approx (AllOffers h) o) (cs : Cut β s)
    (side : Side h i (action (g.Y s))) : ∃ u e N V, g.r i u e s N V := by
  rcases (g.step s cs).2 with ⟨idle, _⟩ | ⟨j, v, T, act, elig, _⟩
  · exact (side.1 idle).elim
  have ij := side.2
  simp only [act, encode, triple, fst_pair, bit] at ij
  subst j
  obtain ⟨e, N, V, rfl, _⟩ := op.subset cs elig.2.2.1
  exact ⟨v, e, N, V, cs, act⟩

theorem matches_iff (op : Approx (AllOffers h) o) (ct : Cut β t) :
    Matches h i u e (Eval.pair t (g.Y t)) ↔ ∃ N V, g.r i u e t N V := by
  unfold Matches
  rw [snd_pair]
  constructor
  · rintro ⟨side, b, f⟩
    obtain ⟨v, k, N, V, ct, eq⟩ := g.record op ct side
    simp only [eq, encode, block, offer, triple, fst_pair, snd_pair] at b f
    subst v k
    exact ⟨N, V, ct, eq⟩
  · rintro ⟨N, V, _, eq⟩
    rw [eq]
    exact ⟨⟨encode_ne _ _ _ _, fst_pair _ _⟩,
      by simp only [block, encode, triple, fst_pair, snd_pair],
      by simp only [offer, encode, triple, fst_pair, snd_pair]⟩

theorem span (op : Approx (AllOffers h) o) (cs : Cut β s) :
    Span h i u e (g.H s) l ↔ Length g.r i u e s l := by
  unfold Span Length
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨p, hp, k, m⟩
    obtain ⟨t, ts, rfl⟩ := (g.history s cs p).1 hp
    rw [fst_pair] at m
    exact ⟨t, ts, m, (g.matches_iff op (cs.of_mem ts)).1 k⟩
  · rintro ⟨t, ts, m, k⟩
    exact ⟨_, (g.history s cs _).2 ⟨_, ts, rfl⟩, (g.matches_iff op (cs.of_mem ts)).2 k,
      by rw [fst_pair]; exact m⟩

theorem correct (op : Approx (AllOffers h) o) (cs : Cut β s) :
    Correct h i u e (g.H s) (b s) N ↔ Request h g.r b i u e s N := by
  constructor
  · rintro ⟨l, D, q, st, eq⟩
    obtain ⟨δ, hd, ld, de⟩ := (stage_iff h).1 st
    have l' : l = point h hd := Subtype.ext ld
    have D' : D = fine h hd := Subtype.ext de
    subst l D
    exact ⟨δ, hd, (g.span op cs).1 q, eq⟩
  · rintro ⟨δ, hd, q, eq⟩
    exact ⟨point h hd, fine h hd, (g.span op cs).2 q,
      (stage_iff h).2 ⟨δ, hd, rfl, rfl⟩, eq⟩

theorem pending (op : Approx (AllOffers h) o) (cs : Cut β s) :
    Pending h i u e (g.H s) (b s) (g.Y s) ↔ Suspended g.r b g.y i u e s := by
  constructor
  · rintro ⟨p, hp, k, m, n⟩
    obtain ⟨t, ts, rfl⟩ := (g.history s cs p).1 hp
    obtain ⟨N, V, r⟩ := (g.matches_iff op (cs.of_mem ts)).1 k
    simp only [snd_pair, r.2, encode, triple, input, output, offer, fst_pair] at m n
    exact ⟨t, N, V, ts, r, m, n⟩
  · rintro ⟨t, N, V, ts, r, m, n⟩
    refine ⟨_, (g.history s cs _).2 ⟨_, ts, rfl⟩, (g.matches_iff op (cs.of_mem ts)).2
      ⟨N, V, r⟩, ?_⟩
    simp only [snd_pair, r.2, encode, triple, input, output, offer, fst_pair]
    exact ⟨m, n⟩

theorem native_y (i : Bool) : Native2 Mem (fun s Z => Cut β s ∧ g.y i s = Z) := by
  have c (j : Fin 2) := (@Term.coord (Obj β) 2 j).lift
  have b := simple_batch i (Term.last (v := coords (α := Obj β) 2)).simple
  apply ((g.native.apply (c 0) .last).conj (.matrix (b.eq (c 1).simple))).ex.congr
  intro w
  change (∃ P, (Cut β (w 0) ∧ g.Y (w 0) = P) ∧ batch i P = w 1) ↔ Cut β (w 0) ∧ batch i (g.Y (w 0)) = w 1
  exact ⟨fun ⟨_, ⟨s, e⟩, m⟩ => ⟨s, e.symm ▸ m⟩, fun ⟨cs, z⟩ => ⟨_, ⟨cs, rfl⟩, z⟩⟩

theorem native_X (i : Bool) : Native1 Mem (g.X i) := by
  have c := (@Term.coord (Obj β) 1 0).lift.lift
  have s := (Term.last (v := coords (α := Obj β) 1)).lift
  apply (((g.native_y i).apply s .last).conj (.matrix (.mem c .last))).ex.ex.congr
  intro w
  exact ⟨fun ⟨s, _, ⟨cs, e⟩, m⟩ => ⟨s, cs, e.symm ▸ m⟩,
    fun ⟨s, cs, m⟩ => ⟨s, _, ⟨cs, rfl⟩, m⟩⟩

theorem native_r (i : Bool) : Native5 Mem (g.r i) := by
  have c (j : Fin 5) := (@Term.coord (Obj β) 5 j).lift
  have a := simple_action (Term.last (v := coords (α := Obj β) 5)).simple
  have b := simple_triple (Term.param (boolObj h i)).simple (c 0).simple
    (simple_triple_of_terms (c 1) (c 3) (c 4))
  apply ((g.native.apply (c 2) .last).conj (.matrix (a.eq b))).ex.congr
  intro w
  exact ⟨fun ⟨_, ⟨s, e⟩, m⟩ => ⟨s, e.symm ▸ m⟩, fun ⟨cs, z⟩ => ⟨_, ⟨cs, rfl⟩, z⟩⟩

theorem idle (op : Approx (AllOffers h) o) :
    Native1 Mem (fun s => Cut β s ∧ ∀ i u, ¬ At g.r i u s) := by
  have c := (@Term.coord (Obj β) 1 0).lift
  have a := simple_action (Term.last (v := coords (α := Obj β) 1)).simple
  apply ((g.native.apply c .last).conj (.matrix (a.eq (Term.param (ops h).empty).simple))).ex.congr
  intro w
  change (∃ P, (Cut β (w 0) ∧ g.Y (w 0) = P) ∧ action P = (ops h).empty) ↔ _
  constructor
  · rintro ⟨_, ⟨cs, rfl⟩, idle⟩
    refine ⟨cs, ?_⟩
    rintro i u ⟨e, N, V, _, act⟩
    exact encode_ne _ _ _ _ (act.symm.trans idle)
  · rintro ⟨cs, no⟩
    refine ⟨_, ⟨cs, rfl⟩, ?_⟩
    rcases (g.step _ cs).2 with ⟨z, _⟩ | ⟨i, u, T, act, elig, _⟩
    · exact z
    obtain ⟨e, N, V, rfl, _⟩ := op.subset cs elig.2.2.1
    exact (no i u ⟨e, N, V, cs, act⟩).elim

theorem unique : ∀ i u e s N V j v k M W, g.r i u e s N V → g.r j v k s M W →
    i = j ∧ u = v ∧ e = k ∧ N = M ∧ V = W := by
  rintro i u e s N V j v k M W ⟨_, p⟩ ⟨_, q⟩
  have eq := p.symm.trans q
  simp only [encode, triple_eq, bit] at eq
  exact eq

theorem acts (op : Approx (AllOffers h) o) : ∀ i u e s N V, g.r i u e s N V →
    Cut β s ∧ Cut μ u ∧ (∃ Q, R u s Q ∧ Mem e Q) ∧
    Request h g.r b i u e s N ∧ SectionOfCode h e (Eval.pair N V) ∧
    (∀ x, Mem x V → ¬ Mem x (g.y i s)) ∧ ¬ Suspended g.r b g.y i u e s := by
  rintro i u e s N V ⟨cs, p⟩
  rcases (g.step s cs).2 with ⟨z, _⟩ | ⟨j, v, T, act, elig, _⟩
  · exact (encode_ne _ _ _ _ (p.symm.trans z)).elim
  obtain ⟨k, M, W, rfl, sec⟩ := op.subset cs elig.2.2.1
  have eq := p.symm.trans act
  simp only [encode, triple_eq, bit] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨_, cu, _, m, np, req, safe⟩ := elig
  simp only [triple, input, output, fst_pair, snd_pair] at m np req safe
  exact ⟨cs, cu, m, (g.correct op cs).1 req, sec, safe, mt (g.pending op cs).2 np⟩

theorem side (ap : Approx A a) (i : Bool) : Approx (g.X i) (g.y i) := by
  refine ⟨g.native_y i, ?_, fun _ => Iff.rfl⟩
  intro s t ct st x m
  have a := ((g.step s (ct.of_mem st)).1 i x).1 m
  exact ((g.step t ct).1 i x).2 ⟨ap.mono s t ct st x a.1,
    .inl ((g.previous ct).2 ⟨s, st, m⟩)⟩

theorem not_both (ap : Approx A a) (cs : Cut β s) :
    Mem x (g.y false s) → ¬ Mem x (g.y true s) := by
  induction s using WellFounded.induction
      (InvImage.wf (fun t : Obj β => t.val) ZFSet.mem_wf) with
  | h s ih =>
    intro mf mt
    have f := (((g.step s cs).1 false x).1 mf).2
    have t := (((g.step s cs).1 true x).1 mt).2
    rcases f with f | ⟨nt, r⟩
    · rcases t with t | ⟨nf, _⟩
      · obtain ⟨p, ps, hp⟩ := (g.previous cs).1 f
        obtain ⟨q, qs, hq⟩ := (g.previous cs).1 t
        have cp := cs.of_mem ps
        have cq := cs.of_mem qs
        rcases Tame.compare cp cq with pq | rfl | qp
        · exact ih q qs cq ((g.side ap false).mono _ _ cq pq x hp) hq
        · exact ih p ps cp hp hq
        · exact ih p ps cp hp ((g.side ap true).mono _ _ cp qp x hq)
      · exact nf f
    · rcases t with t | ⟨_, r'⟩
      · exact nt t
      · exact (show ¬ Right h (g.H s) x from r) r'

theorem part (ap : Approx A a) : Partition A g.X := by
  refine ⟨g.native_X, ?_, ?_⟩
  · intro x
    have sub (i) (m : g.X i x) : A x := by
      obtain ⟨s, cs, p⟩ := m
      exact ap.subset cs (((g.step s cs).1 i x).1 p).1
    refine ⟨?_, fun z => z.elim (sub false) (sub true)⟩
    intro m
    obtain ⟨s, cs, p⟩ := (ap.cover x).1 m
    have a (i) (e : Assigned h i (g.H s) x) : g.X i x :=
      ⟨s, cs, ((g.step s cs).1 i x).2 ⟨p, e⟩⟩
    by_cases f : Previous false (g.H s) x
    · exact .inl (a false (.inl f))
    by_cases t : Previous true (g.H s) x
    · exact .inr (a true (.inl t))
    by_cases r : Right h (g.H s) x
    · exact .inr (a true (.inr ⟨f, r⟩))
    · exact .inl (a false (.inr ⟨t, r⟩))
  · rintro x ⟨s, cs, p⟩ ⟨t, ct, q⟩
    rcases Tame.compare cs ct with st | rfl | ts
    · exact g.not_both ap ct ((g.side ap false).mono _ _ ct st x p) q
    · exact g.not_both ap cs p q
    · exact g.not_both ap cs p ((g.side ap true).mono _ _ cs ts x q)

end Execution

end OrdinalRecursion.Splitting.Avoid
