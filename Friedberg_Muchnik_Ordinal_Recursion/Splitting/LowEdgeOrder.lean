module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeOrder
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongTime

@[expose] public section

namespace OrdinalRecursion.Splitting.Report.LowEdge

open Ordinal Order Pairing High Outer LowLong Schedule

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {x y z : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y : Γ → Obj β}

def Before (x y : Obj β) :=
  Mem (fst x) (fst y) ∨ fst x = fst y ∧
    (Edge.Code d y → Edge.Code d x ∧ Mem (snd x) (snd y))

theorem before_bounded (x : Simple v X) (y : Simple v Y) :
    Bounded Mem v (fun w => Before d (X w) (Y w)) :=
  ((simple_fst x).mem (simple_fst y)).disj (((simple_fst x).eq (simple_fst y)).conj
    ((Edge.bounded_code d y).implies
      ((Edge.bounded_code d x).conj ((simple_snd x).mem (simple_snd y)))))

noncomputable def pred (y : Obj β) : Obj β :=
  Long.select h d.box fun x => Mem d.width (fst x) ∧ Before d x y

theorem simple_pred (r : Simple v X) : Simple v (fun w => pred d (X w)) :=
  Long.simple_select h (P := fun w x => Mem d.width (fst x) ∧ Before d x (X w))
    (Term.param _).simple (((Term.param _).simple.mem (simple_fst Term.last.simple)).conj
      (before_bounded d Term.last.simple r.lift))

theorem earlier : Mem x (pred d y) ↔ d.Valid x ∧ Before d x y := by
  have r := (@Term.coord (Obj β) 1 0).simple
  have t := ((Term.param d.width).simple.mem (simple_fst r)).conj
    (before_bounded d r (Term.param y).simple)
  rw [pred, Long.mem_select h _ t, Blocks.Valid, and_assoc]

theorem enlarged (m : Mem x (Edge.pred d y)) : Mem x (pred d y) := by
  obtain ⟨v, e⟩ := (Edge.earlier d).mp m
  refine (earlier d).mpr ⟨v, ?_⟩
  rcases e with e|⟨a, b, r⟩
  · exact .inl e
  · exact .inr ⟨a, fun p => ⟨b p, r fun _ => p⟩⟩

theorem compare (p : d.Valid x) (q : d.Valid y) : Mem x (pred d y) ∨ x = y ∨ Mem y (pred d x) :=
  (Edge.compare d p q).imp (enlarged d) (fun e => e.imp_right (enlarged d))

theorem trans (v : d.Valid z) (q : Mem x (pred d y)) (p : Mem y (pred d z)) :
    Mem x (pred d z) := by
  obtain ⟨cx, cy, _⟩ := Edge.coordinates d v
  obtain ⟨hx, u⟩ := (earlier d).mp q
  have t := ((earlier d).mp p).2
  refine (earlier d).mpr ⟨hx, ?_⟩
  rcases u with a|⟨a, b⟩ <;> rcases t with w|⟨w, k⟩
  · exact .inl (((ZFSet.isOrdinal_toZFSet _).mem cx).isTransitive.mem_trans a w)
  · exact .inl (w ▸ a)
  · exact .inl (a.symm ▸ w)
  · refine .inr ⟨a.trans w, fun e => ?_⟩
    obtain ⟨s, j⟩ := k e
    obtain ⟨m, g⟩ := b s
    exact ⟨m, ((ZFSet.isOrdinal_toZFSet _).mem cy).isTransitive.mem_trans g j⟩

theorem code_before (a b : Obj β) (v : d.Valid b) (c : Edge.Code d b)
    (m : Mem a (pred d b)) : ¬ Mem b (pred d a) := by
  intro p
  rcases ((earlier d).mp (trans d v p m)).2 with e|⟨_, q⟩
  · exact ZFSet.mem_irrefl _ e
  · exact ZFSet.mem_irrefl _ (q c).2

theorem equal_block (p : Mem x (pred d y)) (q : Mem y (pred d x)) : fst x = fst y := by
  rcases ((earlier d).mp p).2 with a|⟨a, _⟩
  · rcases ((earlier d).mp q).2 with b|⟨b, _⟩
    · have u := (Edge.coordinates d ((earlier d).mp p).1).1
      exact (ZFSet.mem_irrefl _
        (((ZFSet.isOrdinal_toZFSet _).mem u).isTransitive.mem_trans a b)).elim
    · exact b.symm
  · exact a

variable (l : sigmaOneCof β < projectum β)

def Turn (b n : Obj β) :=
  ∃ t, Mem t d.width ∧ packOrd h l (packOrd h l (snd b) t) (turn h l n) = n

theorem bounded_turn (b : Simple v X) (n : Simple v Y) :
    Bounded Mem v (fun w => Turn d l (X w) (Y w)) :=
  (Term.param d.width).simple.bex
    ((simple_packOrd h l (simple_packOrd h l (simple_snd b.lift) Term.last.simple)
      (simple_turn h l n.lift)).eq n.lift)

theorem turn_unique (a b n : Obj β) (va : d.Valid a) (vb : d.Valid b)
    (u : Turn d l a n) (v : Turn d l b n) (p : Mem a (pred d b)) (q : Mem b (pred d a)) :
    a = b := by
  obtain ⟨_, ca, ea⟩ := Edge.coordinates d va
  obtain ⟨_, cb, eb⟩ := Edge.coordinates d vb
  obtain ⟨t, ht, e⟩ := u
  obtain ⟨s, hs, f⟩ := v
  have i := short h (turn_tick h l n)
  have j := (packOrd_inj (short h (pack_tick h l ca ht)) i
    (short h (pack_tick h l cb hs)) i (e.trans f.symm)).1
  have k := (packOrd_inj (short h ca) (short h ht) (short h cb) (short h hs) j).1
  exact ea.trans ((congrArg₂ Eval.pair (equal_block d p q) k).trans eb.symm)

theorem cofinal (b : Obj β) (v : d.Valid b) (i : Bool) (n : StrictCofinalityIndex β) :
    ∃ m ≥ n, Turn d l b (obj h m) ∧ turn h l (obj h m) = boolObj h i := by
  obtain ⟨_, cb, _⟩ := Edge.coordinates d v
  have t := pack_tick h l cb (obj_cut h n)
  obtain ⟨m, e⟩ := of_cut h (pack_tick h l t (bit_short h i))
  have side : turn h l (obj h m) = boolObj h i := by
    cases i
    · have no : ¬ RightTurn h l (obj h m) := by
        rintro ⟨a, q, u⟩
        have z := packOrd_inj (short h q) (short h (bit_short h true))
          (short h t) (short h (bit_short h false)) (u.trans e.symm)
        exact zero_ne_one h z.2.symm
      simp only [turn, Long.branch, no, ↓reduceIte]
      rfl
    · have yes : RightTurn h l (obj h m) := ⟨_, t, e⟩
      simp only [turn, Long.branch, yes, ↓reduceIte]
      rfl
  refine ⟨m, ?_, ⟨obj h n, obj_cut h n, by rw [side, e]⟩, side⟩
  obtain ⟨j, p, r⟩ := (cut_iff h (Approximation.cap h) _).mp cb
  obtain ⟨k, q, g⟩ := (cut_iff h (Approximation.cap h) _).mp (bit_short h i)
  have d₁ := p.trans_le (kappa_spec h).1
  have d₂ := n.property.trans_le (kappa_spec h).1
  rw [r,g,obj,packOrd_val h l d₁ d₂,
    packOrd_val h l (code_lt_projectum h d₁ d₂) (q.trans_le (kappa_spec h).1)] at e
  exact ((right_le _ _).trans (left_le _ _)).trans_eq ((point_eq h _ _).mp e)

end OrdinalRecursion.Splitting.Report.LowEdge
