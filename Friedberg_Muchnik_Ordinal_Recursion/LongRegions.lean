module

public import Friedberg_Muchnik_Ordinal_Recursion.LongDisplay
public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchLarge
public import Friedberg_Muchnik_Ordinal_Recursion.PairWide

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Pairing

universe u

variable {β : Ordinal.{u}}
  {x y b r w z y' b' r' w' : Obj β}

def Column (h : IsSuccLimit β) (y b r w x : Obj β) : Prop :=
  ∃ i, Cut (projectum β) i ∧ Reads (projectum β) i r w ∧
  ∃ j, Cut (projectum β) j ∧ Reads (projectum β) j b i ∧
  ∃ k, Cut (projectum β) k ∧ Reads (projectum β) k y j ∧ Addresses.Row h (projectum β) x k

def Row (h : IsSuccLimit β) (y b r x : Obj β) : Prop :=
  ∃ w, Cut (projectum β) w ∧ Column h y b r w x

def InBlock (h : IsSuccLimit β) (y x : Obj β) : Prop :=
  ∃ b, Cut (theta β) b ∧ ∃ r, Cut (kappa β) r ∧ Row h y b r x

def Tail (h : IsSuccLimit β) (y n x : Obj β) : Prop :=
  ∃ b, Cut (kappa β) b ∧ ∃ r, Cut (kappa β) r ∧ Mem n r ∧ Row h y b r x

section Domain
variable {h : IsSuccLimit β}

theorem Column.domain (e : Column h y b r w x) : Addresses.Domain h (projectum β) x := by
  obtain ⟨_, _, _, _, _, _, k, _, _, hk, t, ht, q⟩ := e
  exact ⟨t, ht, ht, k, hk, q⟩

theorem Row.domain (e : Row h y b r x) : Addresses.Domain h (projectum β) x := by
  obtain ⟨_, _, m⟩ := e
  exact m.domain

theorem InBlock.domain (e : InBlock h y x) : Addresses.Domain h (projectum β) x := by
  obtain ⟨_, _, _, _, m⟩ := e
  exact m.domain

theorem Tail.domain (e : Tail h y z x) : Addresses.Domain h (projectum β) x := by
  obtain ⟨_, _, _, _, _, m⟩ := e
  exact m.domain

theorem Column.unique (l : CofBelow β) (e : Column h y b r w x) (e' : Column h y' b' r' w' x) :
    y = y' ∧ b = b' ∧ r = r' ∧ w = w' := by
  obtain ⟨i, _, mi, j, _, mj, k, _, mk, a⟩ := e
  obtain ⟨u, _, mu, v, _, mv, s, _, ms, t⟩ := e'
  obtain rfl := Addresses.row_unique h l le_rfl a t
  obtain ⟨rfl, rfl⟩ := mk.determines ms
  obtain ⟨rfl, rfl⟩ := mj.determines mv
  exact ⟨rfl, rfl, mi.determines mu⟩

theorem Row.unique (l : CofBelow β) (e : Row h y b r x) (e' : Row h y' b' r' x) :
    y = y' ∧ b = b' ∧ r = r' := by
  obtain ⟨_, _, c⟩ := e
  obtain ⟨_, _, d⟩ := e'
  obtain ⟨a, b, r, _⟩ := c.unique l d
  exact ⟨a, b, r⟩

theorem InBlock.unique (l : CofBelow β) (e : InBlock h y x) (e' : InBlock h y' x) : y = y' := by
  obtain ⟨_, _, _, _, a⟩ := e
  obtain ⟨_, _, _, _, d⟩ := e'
  exact (a.unique l d).1

end Domain

section Tests
variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {Y B R W X : Γ → Obj β} (h : IsSuccLimit β) (l : CofBelow β)

include h l

theorem simple_reads (a : Simple v Y) (b : Simple v B) (c : Simple v R) :
    Bounded Mem v (fun w => Reads (projectum β) (Y w) (B w) (R w)) :=
  High.simple_matrix (p := Reads (projectum β))
    (bounded_reads h (l.proper h) (.coord 0) (.coord 1) (.coord 2)) a b c

theorem address_row (x : Simple v X) (r : Simple v R) :
    Bounded Mem v (fun w => Addresses.Row h (projectum β) (X w) (R w)) := by
  refine (Addresses.bounded_row h l le_rfl (@Term.coord (Obj β) 2 0) (.coord 1)).subst_simple
    (f := fun w => ![X w, R w]) ?_
  rintro _ ⟨i, rfl⟩
  exact Fin.cases x (fun j => Fin.cases r (fun k => Fin.elim0 k) j) i

theorem bounded_Column (y : Simple v Y) (b : Simple v B) (r : Simple v R)
    (w : Simple v W) (x : Simple v X) :
    Bounded Mem v (fun a => Column h (Y a) (B a) (R a) (W a) (X a)) := by
  let p := point h (l.proper h)
  have i := (Term.last (v := v)).simple
  have j := (Term.last (v := Bind v)).simple
  exact (Term.param p).simple.bex ((simple_reads h l i r.lift w.lift).conj
    ((Term.param p).simple.bex ((simple_reads h l j b.lift.lift i.lift).conj
      ((Term.param p).simple.bex
        ((simple_reads h l Term.last.simple y.lift.lift.lift j.lift).conj
          (address_row h l x.lift.lift.lift Term.last.simple))))))

theorem bounded_Row (y : Simple v Y) (b : Simple v B) (r : Simple v R) (x : Simple v X) :
    Bounded Mem v (fun a => Row h (Y a) (B a) (R a) (X a)) :=
  (Term.param (point h (l.proper h))).simple.bex
    (bounded_Column h l y.lift b.lift r.lift Term.last.simple x.lift)

theorem bounded_InBlock (y : Simple v Y) (x : Simple v X) :
    Bounded Mem v (fun a => InBlock h (Y a) (X a)) :=
  (Term.param (point h ((theta_le h (names h)).trans_lt (l.proper h)))).simple.bex
    ((Term.param (point h ((kappa_spec h).1.trans_lt (l.proper h)))).simple.bex
      (bounded_Row h l y.lift.lift (Term.last (v := v)).lift.simple Term.last.simple x.lift.lift))

theorem bounded_Tail (y : Simple v Y) (n : Simple v R) (x : Simple v X) :
    Bounded Mem v (fun a => Tail h (Y a) (R a) (X a)) := by
  let k := point h ((kappa_spec h).1.trans_lt (l.proper h))
  exact (Term.param k).simple.bex ((Term.param k).simple.bex
    ((n.lift.lift.mem Term.last.simple).conj
      (bounded_Row h l y.lift.lift (Term.last (v := v)).lift.simple Term.last.simple x.lift.lift)))

noncomputable def column (y b r w : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := Column h y b r w)
    (bounded_Column h l (Term.param y).simple (Term.param b).simple (Term.param r).simple
      (Term.param w).simple (Term.coord 0).simple) (point h (l.proper h)))

noncomputable def row (y b r : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := Row h y b r)
    (bounded_Row h l (Term.param y).simple (Term.param b).simple (Term.param r).simple
      (Term.coord 0).simple) (point h (l.proper h)))

noncomputable def block (y : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := InBlock h y)
    (bounded_InBlock h l (Term.param y).simple (Term.coord 0).simple) (point h (l.proper h)))

noncomputable def tail (y n : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := Tail h y n)
    (bounded_Tail h l (Term.param y).simple (Term.param n).simple (Term.coord 0).simple)
    (point h (l.proper h)))

private theorem separated (P : Obj β → Prop)
    (e : ∃ U, ∀ w, Mem w U ↔ Mem w (point h (l.proper h)) ∧ P w)
    (r : ∀ z, P z → Addresses.Domain h (projectum β) z) :
    Mem x (Classical.choose e) ↔ P x :=
  (Classical.choose_spec e x).trans (and_iff_right_of_imp fun m =>
    Addresses.within h l le_rfl (r x m))

theorem mem_column : Mem x (column h l y b r w) ↔ Column h y b r w x := by
  unfold column
  apply separated h l
  exact fun _ e => e.domain

theorem mem_row : Mem x (row h l y b r) ↔ Row h y b r x := by
  unfold row
  apply separated h l
  exact fun _ e => e.domain

theorem mem_block : Mem x (block h l y) ↔ InBlock h y x := by
  unfold block
  apply separated h l
  exact fun _ e => e.domain

theorem mem_tail : Mem x (tail h l y z) ↔ Tail h y z x := by
  unfold tail
  apply separated h l
  exact fun _ e => e.domain

theorem simple_column (y : Simple v Y) (b : Simple v B) (r : Simple v R) (w : Simple v W) :
    Simple v (fun a => column h l (Y a) (B a) (R a) (W a)) := by
  refine (Term.param (point h (l.proper h))).simple.of_filter
    (bounded_Column h l y.lift b.lift r.lift w.lift Term.last.simple) ?_
  intro a x
  rw [mem_column]
  exact (and_iff_right_of_imp fun e => Addresses.within h l le_rfl e.domain).symm

theorem simple_row (y : Simple v Y) (b : Simple v B) (r : Simple v R) :
    Simple v (fun a => row h l (Y a) (B a) (R a)) := by
  refine (Term.param (point h (l.proper h))).simple.of_filter
    (bounded_Row h l y.lift b.lift r.lift Term.last.simple) ?_
  intro a x
  rw [mem_row]
  exact (and_iff_right_of_imp fun e => Addresses.within h l le_rfl e.domain).symm

theorem simple_block (y : Simple v Y) : Simple v (fun a => block h l (Y a)) := by
  refine (Term.param (point h (l.proper h))).simple.of_filter
    (bounded_InBlock h l y.lift Term.last.simple) ?_
  intro a x
  rw [mem_block]
  exact (and_iff_right_of_imp fun e => Addresses.within h l le_rfl e.domain).symm

theorem simple_tail (y : Simple v Y) (n : Simple v R) :
    Simple v (fun a => tail h l (Y a) (R a)) := by
  refine (Term.param (point h (l.proper h))).simple.of_filter
    (bounded_Tail h l y.lift n.lift Term.last.simple) ?_
  intro a x
  rw [mem_tail]
  exact (and_iff_right_of_imp fun e => Addresses.within h l le_rfl e.domain).symm

end Tests
end
end OrdinalRecursion.Long
