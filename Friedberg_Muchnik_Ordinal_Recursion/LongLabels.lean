module

public import Friedberg_Muchnik_Ordinal_Recursion.LongDisplay
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingLists
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingPrediction
public import Friedberg_Muchnik_Ordinal_Recursion.ShortFields

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Schedule Pairing

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}

structure Event (β ρ : Ordinal.{u}) where
  kind : Fin 5
  block : Block β
  label : Set.Iio ρ
  time : Tick β
  birth : Tick β
  index : Tick β
  side : Bool

structure Labels (h : IsSuccLimit β) (l : CofBelow β) (ρ : Ordinal.{u}) where
  long : kappa β < theta β
  le : ρ ≤ theta β
  kappa : OrdinalRecursion.kappa β ≤ ρ
  card : MCardinal β ρ
  F : Obj β
  L : Obj β
  I : Obj β
  pred : Marked.Prediction h l F
  mode : (ρ = theta β ∧ LimitOfCardinals β ρ) ∨
    ∃ (a : SuccessorData β (theta β) ρ) (s : Outer.System h a),
      Outer.Families (theta β) ρ L I ∧ ∀ P, StrictPredicate Mem P → s.Predicts L P

theorem system_exists (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β) :
    ∃ ρ, Nonempty (Labels h l ρ) := by
  obtain ⟨F, p⟩ := Marked.prediction_exists h l
  have card := theta_mCardinal h l
  have wk := omega0_le_of_isSuccLimit (kappa_limit h)
  rcases successor_or_limit h card (wk.trans_lt s) le_rfl with ⟨μ, a⟩ | v
  · obtain ⟨g, L, I, _, _, f, q⟩ := Outer.prediction_lists h l a
    exact ⟨μ, ⟨⟨s, a.smaller.le, a.greatest _ s wk (kappa_mCardinal h l), a.previous, F, L, I, p,
      .inr ⟨a, g, f, q⟩⟩⟩⟩
  · exact ⟨_, ⟨⟨s, le_rfl, s.le, card, F, zeroObj h, zeroObj h, p, .inl ⟨rfl, v⟩⟩⟩⟩

namespace Labels

variable (t : Labels h l ρ)

include t in
theorem full : SuccessorData β (theta β) ρ ∨ ρ = theta β := by
  rcases t.mode with v | ⟨a, _⟩
  · exact .inr v.1
  · exact .inl a

include t in
theorem infinite : ω ≤ ρ := (omega0_le_of_isSuccLimit (kappa_limit h)).trans t.kappa

include t in
theorem limit : IsSuccLimit ρ := t.card.isSuccLimit h t.infinite

include t in
theorem bound : ρ ≤ projectum β := t.le.trans (theta_le h (names h))

noncomputable def labelObj (b : Set.Iio ρ) : Obj β := point h (b.property.trans t.card.1)

theorem labelObj_mem (a b : Set.Iio ρ) : Mem (t.labelObj a) (t.labelObj b) ↔ a < b :=
  point_mem h _ _

theorem labelObj_eq (a b : Set.Iio ρ) : t.labelObj a = t.labelObj b ↔ a = b :=
  (point_eq h _ _).trans Subtype.val_inj

theorem labelObj_cut (a : Set.Iio ρ) : Cut ρ (t.labelObj a) :=
  (cut_point h _).mpr a.property

theorem of_label_cut {x : Obj β} (cx : Cut ρ x) : ∃ b : Set.Iio ρ, x = t.labelObj b := by
  obtain ⟨b, hb, r⟩ := (cut_iff h t.card.1.le x).mp cx
  exact ⟨⟨b, hb⟩, r⟩

def marked (_ : Labels h l ρ) : Prop := OrdinalRecursion.kappa β < ρ

def BlockOK (_ : Labels h l ρ) (y : Block β) : Prop :=
  (ρ = theta β ∧ y.val = 0) ∨ ρ < y.val

def Origin (b i d U : Obj β) : Prop :=
  (t.marked ∧ RowAt t.F b (Marked.triple i d U)) ∨
    (¬t.marked ∧ U = zeroObj h ∧ Reads ρ b i d)

def Attach (y a d V : Obj β) : Prop :=
  (ρ = theta β ∧ y = zeroObj h ∧ V = zeroObj h ∧ a = d) ∨
  (ρ < theta β ∧ Mem (point h t.card.1) y ∧
    ∃ j, Cut ρ j ∧ ∃ k, Cut ρ k ∧ Reads ρ d j k ∧ Outer.Value t.I y a j ∧ Outer.Value t.L y k V)

def Spec (y b i a U V : Obj β) : Prop :=
  Cut (theta β) y ∧ Cut ρ b ∧ (i = Short.bit h false ∨ i = Short.bit h true) ∧
  Cut (theta β) a ∧ ∃ d, Cut ρ d ∧ t.Origin b i d U ∧ t.Attach y a d V

section
variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {y b i a d U V : Γ → Obj β}

theorem const_bounded (h : IsSuccLimit β) (p : Prop) :
    Bounded Mem v (fun _ => p) := by
  have q : Bounded Mem v (fun _ => zeroObj h = zeroObj h) := .eq (.param _) (.param _)
  by_cases z : p
  · exact q.congr (fun _ => iff_of_true rfl z)
  · exact q.neg.congr (fun _ => iff_of_false (fun n => n rfl) z)

theorem bounded_origin (hb : Term v b) (hi : Term v i) (hd : Term v d) (hu : Term v U) :
    Bounded Mem v (fun w => t.Origin (b w) (i w) (d w) (U w)) := by
  have p := Eval.simple_pair hi.simple (Eval.simple_pair hd.simple hu.simple)
  have q : Bounded Mem v (fun w => RowAt t.F (b w) (Marked.triple (i w) (d w) (U w))) := by
    apply ((Eval.simple_pair hb.simple p).mem (Term.param t.F).simple).congr
    intro w
    unfold RowAt Mem
    rw [orderedObj_val]
    rfl
  have m := const_bounded (v := v) h t.marked
  exact (m.conj q).disj (m.neg.conj ((Bounded.eq hu (.param (zeroObj h))).conj
    (bounded_reads h t.card.1 hb hi hd)))

theorem bounded_attach (hy : Term v y) (ha : Term v a) (hd : Term v d) (hv : Term v V) :
    Bounded Mem v (fun w => t.Attach (y w) (a w) (d w) (V w)) := by
  have z := Term.param (v := v) (zeroObj h)
  have r := Term.param (v := v) (point h t.card.1)
  have j := Term.last (v := v)
  have k := Term.last (v := Bind v)
  have s := (bounded_reads h t.card.1 hd.lift.lift j.lift k).conj
    ((Outer.value_bounded t.I hy.lift.lift ha.lift.lift j.lift).conj
      (Outer.value_bounded t.L hy.lift.lift k hv.lift.lift))
  exact ((const_bounded h (ρ = theta β)).conj ((Bounded.eq hy z).conj
    ((Bounded.eq hv z).conj (.eq ha hd)))).disj ((const_bounded h (ρ < theta β)).conj
      ((Bounded.mem r hy).conj (r.simple.bex (r.lift.simple.bex s))))

theorem bounded (hy : Term v y) (hb : Term v b) (hi : Term v i)
    (ha : Term v a) (hu : Term v U) (hv : Term v V) :
    Bounded Mem v (fun w => t.Spec (y w) (b w) (i w) (a w) (U w) (V w)) := by
  have m := (theta_mCardinal h l).1
  have r := Term.param (v := v) (point h t.card.1)
  have s := (t.bounded_origin hb.lift hi.lift .last hu.lift).conj
    (t.bounded_attach hy.lift ha.lift .last hv.lift)
  exact (Bounded.cut h m.le hy).conj ((Bounded.cut h t.card.1.le hb).conj
    (((Bounded.eq hi (.param (Short.bit h false))).disj (.eq hi (.param (Short.bit h true)))).conj
      ((Bounded.cut h m.le ha).conj (r.simple.bex s))))

end

theorem origin_single {b i d U j e W : Obj β} (hb : Cut ρ b)
    (p : t.Origin b i d U) (q : t.Origin b j e W) : i = j ∧ d = e ∧ U = W := by
  rcases p with ⟨m, p⟩ | ⟨m, u, p⟩ <;> rcases q with ⟨n, q⟩ | ⟨n, w, q⟩
  · have s := t.pred.total (toZFSet_subset_toZFSet_iff.mpr t.bound hb)
    have v := s.unique p q
    simpa only [Marked.triple, Eval.pair_eq] using v
  · exact (n m).elim
  · exact (m n).elim
  · exact ⟨(p.determines q).1, (p.determines q).2, u.trans w.symm⟩

theorem attach_single {y a d V c W : Obj β} (p : t.Attach y a d V)
    (q : t.Attach y c d W) : a = c ∧ V = W := by
  rcases p with ⟨f, _, v, r⟩ | ⟨s, _, j, _, k, hk, p, u, v⟩ <;>
    rcases q with ⟨g, _, w, t'⟩ | ⟨x, _, j', _, k', _, q, u', v'⟩
  · exact ⟨r.trans t'.symm, v.trans w.symm⟩
  · exact (x.ne f).elim
  · exact (s.ne g).elim
  · rcases t.mode with z | ⟨_, _, g, _⟩
    · exact (s.ne z.1).elim
    obtain ⟨rfl, rfl⟩ := p.determines q
    exact ⟨(g.inj_iff _ _ _ _ _ u u').mpr rfl,
      (g.list_total _ _ (g.list_domain _ _ _ v).1 hk).unique v v'⟩

theorem single {y b i a U V j c W X : Obj β} (p : t.Spec y b i a U V)
    (q : t.Spec y b j c W X) : i = j ∧ a = c ∧ U = W ∧ V = X := by
  obtain ⟨_, hb, _, _, d, _, o, m⟩ := p
  obtain ⟨_, _, _, _, e, _, u, n⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := t.origin_single hb o u
  obtain ⟨rfl, rfl⟩ := t.attach_single m n
  exact ⟨rfl, rfl, rfl, rfl⟩

end Labels
end
end OrdinalRecursion.Long
