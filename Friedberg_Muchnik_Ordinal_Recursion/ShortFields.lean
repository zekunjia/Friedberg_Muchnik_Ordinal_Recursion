module

public import Friedberg_Muchnik_Ordinal_Recursion.ShortSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Projection
public import Friedberg_Muchnik_Ordinal_Recursion.HighObjects

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal ZFSet Schedule Addresses High Single Eval

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

noncomputable def bit (i : Bool) : Obj β := if i then oneObj h else zeroObj h

theorem bit_mem (i : Bool) : Mem (bit h i) (Decision.two h) := by
  cases i
  · exact Decision.zero_mem_two h
  · exact Decision.one_mem_two h

theorem bit_eq (i j : Bool) : bit h i = bit h j ↔ i = j := by
  cases i <;> cases j <;> simp [bit, zero_ne_one h, (zero_ne_one h).symm]

theorem bit_pool (i : Bool) : Mem (bit h i) (pool h l) := by
  have p := projectum_limit h
  apply in_pool
  cases i
  · exact (cut_point h h.pos).2 p.pos
  · exact (cut_point h (h.succ_lt h.pos)).2 (p.succ_lt p.pos)

theorem tick_pool (t : Tick β) : Mem (obj h t) (pool h l) :=
  in_pool h l ((cut_point h _).2 (short_cut h t.property))

theorem no_mem (x : Obj β) : ¬Mem x (zeroObj h) := by
  change x.val ∉ (0 : Ordinal.{u}).toZFSet
  rw [toZFSet_zero]
  exact notMem_empty _

theorem member_of_ne {Y : Obj β} (d : Y ≠ zeroObj h) : ∃ x, Mem x Y := by
  by_contra no
  exact d (obj_ext fun x => iff_of_false (fun a => no ⟨x, a⟩) (no_mem h x))

noncomputable def packet (thin side visit send label marker birth support : Obj β) : Obj β :=
  Eval.pair (Eval.pair (Eval.pair thin side) (Eval.pair visit send))
    (Eval.pair (Eval.pair label marker) (Eval.pair birth support))

noncomputable def store (data s r : Obj β) : Obj β :=
  Eval.pair data (Eval.pair s r)

noncomputable def response (X : Obj β) := snd (snd (fst X))
noncomputable def payload (X : Obj β) := fst (fst (fst X))
noncomputable def exposed (X : Obj β) := fst (snd (fst X))

noncomputable def smallKey (m : Obj β) := fst (fst (fst (fst m)))
noncomputable def side (m : Obj β) := snd (fst (fst (fst m)))
noncomputable def visiting (m : Obj β) := fst (snd (fst (fst m)))
noncomputable def sending (m : Obj β) := snd (snd (fst (fst m)))
noncomputable def label (m : Obj β) := fst (fst (snd (fst m)))
noncomputable def marker (m : Obj β) := snd (fst (snd (fst m)))
noncomputable def birth (m : Obj β) := fst (snd (snd (fst m)))
noncomputable def support (m : Obj β) := snd (snd (snd (fst m)))
noncomputable def exposure (m : Obj β) := fst (snd m)
noncomputable def actionRow (m : Obj β) := snd (snd m)

def ResponseRow (Y r : Obj β) : Prop :=
  (Y = zeroObj h ∧ r = domain h l) ∨
    (Y ≠ zeroObj h ∧ Cut (kappa β) r ∧ ∀ x, Mem x Y → Row h (kappa β) x r)

def Project (X m : Obj β) : Prop :=
  ∃ r, Mem r (pool h l) ∧ ResponseRow h l (response X) r ∧
    m = store (payload X) (exposed X) r

theorem row_single {Y r s : Obj β}
    (a : ResponseRow h l Y r) (b : ResponseRow h l Y s) : r = s := by
  rcases a with ⟨z, rfl⟩ | ⟨ne, _, u⟩
  · exact b.elim (fun p => p.2.symm) (fun p => (p.1 z).elim)
  rcases b with ⟨z, _⟩ | ⟨_, _, v⟩
  · exact (ne z).elim
  obtain ⟨x, hx⟩ := member_of_ne h ne
  exact row_unique h l (kappa_spec h).1 (u _ hx) (v _ hx)

section
variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {x r : Γ → Obj β}

theorem response_test (hx : Simple v x) (hr : Term v r) :
    Bounded Mem v (fun w => ResponseRow h l (x w) (r w)) := by
  have z := hx.eq (Term.param (zeroObj h)).simple
  exact (z.conj (.eq hr (.param (domain h l)))).disj (z.neg.conj
    ((Bounded.cut h (Approximation.cap h) hr).conj
      (hx.ball (bounded_row h l (kappa_spec h).1 .last hr.lift))))

end

theorem projection : Projection (Project h l) := by
  constructor
  · have x := (@Term.coord (Obj β) 2 0).lift.simple
    have u := simple_fst x
    have e := simple_snd u
    have z := Eval.simple_pair (simple_fst (simple_fst u))
      (Eval.simple_pair (simple_fst e) Term.last.simple)
    exact (Term.param (pool h l)).simple.bex
      ((response_test h l (simple_snd e) .last).conj ((Term.coord 1).lift.simple.eq z))
  · rintro X m n ⟨r, _, a, rfl⟩ ⟨s, _, b, rfl⟩
    rw [row_single h l a b]

theorem project_record {C s Y w m : Obj β} :
    Project h l (record C s Y w) m ↔ ∃ r, Mem r (pool h l) ∧ ResponseRow h l Y r ∧
      m = store (fst C) s r := by
  simp only [Project, response, record, output, payload, exposed, fst_pair, snd_pair]

theorem store_small {data s r : Obj β} (d : Mem data (pool h l))
    (u : Cut (c β) s) (v : Mem r (pool h l)) : Mem (store data s r) (pool h l) :=
  pool_pair h l d (pool_pair h l (in_pool h l (toZFSet_subset_toZFSet_iff.2 l.1.le u)) v)

theorem response_small {Y r : Obj β} (a : ResponseRow h l Y r) : Mem r (pool h l) := by
  apply in_pool
  rcases a with ⟨_, rfl⟩ | ⟨_, hr, _⟩
  · exact (cut_point h _).2 ((kappa_le h).trans_lt l.2)
  · exact toZFSet_subset_toZFSet_iff.2 (kappa_spec h).1 hr

end OrdinalRecursion.Short
