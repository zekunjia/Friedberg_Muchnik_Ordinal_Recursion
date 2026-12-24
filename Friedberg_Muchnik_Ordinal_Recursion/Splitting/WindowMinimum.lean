module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.WindowNames

@[expose] public section

namespace OrdinalRecursion.Splitting.Window

open Order Ordinal Approximation Transfinite High Eval

universe u
variable {β i n b : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}} {G : Obj β}

def Segment (f : Ordinal.{u} → Ordinal.{u}) (i n : Ordinal.{u}) :=
  {y | ∃ j, i < j ∧ j < n ∧ f j = y}

noncomputable def minimum (f : Ordinal.{u} → Ordinal.{u}) (i n : Ordinal.{u}) : Ordinal.{u} :=
  open Classical in if (Segment f i n).Nonempty then sInf (Segment f i n) else 0

theorem minimum_empty (e : ¬ (Segment f i n).Nonempty) : minimum f i n = 0 :=
  ite_eq_right e

theorem minimum_mem (e : (Segment f i n).Nonempty) : minimum f i n ∈ Segment f i n := by
  unfold minimum
  rw [ite_eq_left e]
  exact csInf_mem e

theorem minimum_le (e : b ∈ Segment f i n) : minimum f i n ≤ b := by
  unfold minimum
  rw [ite_eq_left (show (Segment f i n).Nonempty from ⟨b, e⟩)]
  exact csInf_le ⟨0, fun _ _ => zero_le⟩ e

theorem minimum_lt (h : IsSuccLimit β) (m : StrictMap β (kappa β) (theta β) f)
    (a : n ≤ kappa β) : minimum f i n < theta β := by
  by_cases e : (Segment f i n).Nonempty
  · obtain ⟨j, _, p, q⟩ := minimum_mem e
    rw [← q]
    exact m.maps _ (p.trans_le a)
  · rw [minimum_empty e]
    exact (limit h).pos

theorem attained (h : IsSuccLimit β) (f : Ordinal.{u} → Ordinal.{u}) (l : i < kappa β) :
    ∃ j, i < j ∧ j < kappa β ∧ f j = minimum f i (kappa β) :=
  minimum_mem (show (Segment f i (kappa β)).Nonempty from
    ⟨_, succ i, lt_succ _, (kappa_limit h).succ_lt l, rfl⟩)

theorem stable (h : IsSuccLimit β) (f : Ordinal.{u} → Ordinal.{u}) (l : i < kappa β) :
    ∃ b < kappa β, ∀ n < kappa β, b ≤ n → minimum f i n = minimum f i (kappa β) := by
  obtain ⟨j, a, c, r⟩ := attained h f l
  refine ⟨_, (kappa_limit h).succ_lt c, fun n p b => ?_⟩
  have q : minimum f i (kappa β) ∈ Segment f i n := ⟨j, a, succ_le_iff.1 b, r⟩
  apply le_antisymm (minimum_le q)
  obtain ⟨x, e, d, w⟩ := minimum_mem ⟨_, q⟩
  exact minimum_le ⟨x, e, d.trans p, w⟩

def Select (G x y : Obj β) :=
  ((¬ ∃ r, Mem r G ∧ Mem x (fst r)) ∧ y.val = (0 : Ordinal.{u}).toZFSet) ∨
    ((∃ r, Mem r G ∧ Mem x (fst r) ∧ snd r = y) ∧
      ¬ ∃ r, Mem r G ∧ Mem x (fst r) ∧ Mem (snd r) y)

theorem select_bounded (h : IsSuccLimit β) {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
    {g x y : Γ → Obj β} (p : Term v g) (q : Term v x) (r : Term v y) :
    Bounded Mem v (fun w => Select (g w) (x w) (y w)) := by
  have a := q.lift.simple.mem (simple_fst Term.last.simple)
  have b := simple_snd (Term.last (v := v)).simple
  have e := (Bounded.eq (R := Mem) r (.param (point h h.pos))).congr
    (show ∀ w, y w = point h h.pos ↔ (y w).val = (0 : Ordinal.{u}).toZFSet from
      fun _ => ⟨fun s => congrArg Subtype.val s, fun s => Subtype.ext s⟩)
  exact ((p.simple.bex a).neg.conj e).disj
    ((p.simple.bex (a.conj (b.eq r.lift.simple))).conj
      (p.simple.bex (a.conj (b.mem r.lift.simple))).neg)

theorem select_iff (h : IsSuccLimit β) (m : StrictMap β (kappa β) (theta β) f)
    (hn : n < kappa β) (u : Prefix (Graph (kappa β) f) (point h (hn.trans_le m.dom)) G)
    {x y : Obj β} (hx : i.toZFSet = x.val) :
    Select G x y ↔ (minimum f i n).toZFSet = y.val := by
  have read (r : Obj β) (e : Mem r G) (v : Mem x (fst r)) :
      ∃ b ∈ Segment f i n, b.toZFSet = (snd r).val := by
    obtain ⟨z, p, w, ⟨j, _, eq, a⟩, rfl⟩ := (u.2 _).1 e
    rw [fst_pair] at v
    rw [snd_pair]
    have c : i < j := toZFSet_mem_toZFSet_iff.1
      (show i.toZFSet ∈ j.toZFSet by rw [hx, eq]; exact v)
    have d : j < n := toZFSet_mem_toZFSet_iff.1
      (show j.toZFSet ∈ n.toZFSet by rw [eq]; exact p)
    exact ⟨_, ⟨j, c, d, rfl⟩, a⟩
  have row (b : Ordinal.{u}) (p : b ∈ Segment f i n) :
      ∃ r, Mem r G ∧ Mem x (fst r) ∧ b.toZFSet = (snd r).val := by
    obtain ⟨j, c, d, rfl⟩ := p
    let z := point h ((d.trans hn).trans_le m.dom)
    let w := point h ((m.maps j (d.trans hn)).trans_le m.cod)
    refine ⟨pair z w, (u.2 _).2 ⟨z, (point_mem h _ _).2 d, w,
      ⟨j, d.trans hn, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
    · rw [fst_pair]
      exact mem_toZFSet_iff.2 ⟨_, c, hx⟩
    · rw [snd_pair]; rfl
  constructor
  · rintro (⟨e, a⟩ | ⟨⟨r, p, q, rfl⟩, e⟩)
    · have none : ¬ (Segment f i n).Nonempty := by
        rintro ⟨b, m⟩
        obtain ⟨r, p, q, _⟩ := row b m
        exact e ⟨r, p, q⟩
      rw [minimum_empty none, a]
    obtain ⟨b, m, eq⟩ := read r p q
    rw [← eq]
    apply congrArg toZFSet
    apply (minimum_le m).eq_of_not_lt
    intro lt
    obtain ⟨s, g, a, v⟩ := row _ (minimum_mem ⟨b, m⟩)
    exact e ⟨s, g, a, (show (snd s).val ∈ (snd r).val by
      rw [← v, ← eq]
      exact toZFSet_mem_toZFSet_iff.2 lt)⟩
  · intro eq
    by_cases a : (Segment f i n).Nonempty
    · obtain ⟨r, p, q, v⟩ := row _ (minimum_mem a)
      refine .inr ⟨⟨r, p, q, Subtype.ext (v.symm.trans eq)⟩, ?_⟩
      rintro ⟨s, m, t, l⟩
      obtain ⟨b, k, w⟩ := read s m t
      exact (minimum_le k).not_gt (toZFSet_mem_toZFSet_iff.1
        (show b.toZFSet ∈ (minimum f i n).toZFSet by rw [w, eq]; exact l))
    · rw [minimum_empty a] at eq
      refine .inl ⟨?_, eq.symm⟩
      rintro ⟨r, m, t⟩
      obtain ⟨b, k, _⟩ := read r m t
      exact a ⟨b, k⟩

end OrdinalRecursion.Splitting.Window
