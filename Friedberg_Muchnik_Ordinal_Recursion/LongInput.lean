module

public import Friedberg_Muchnik_Ordinal_Recursion.LongDecide
public import Friedberg_Muchnik_Ordinal_Recursion.LongEventCodes

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High Eval

universe u

variable {β : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}

structure Input (β : Ordinal.{u}) where
  bound : Obj β
  time : Obj β
  prev : Obj β
  primary : Obj β
  reserve : Obj β
  src : Obj β
  dst : Obj β
  cut : Obj β
  display : Obj β
  level : Obj β
  opens : Obj β
  oldBits : Obj β
  visits : Obj β
  births : Obj β
  columns : Obj β
  cand : Obj β
  elig : Obj β
  big : Obj β
  archive : Obj β
  rest : Obj β

noncomputable def trip (x y z : Obj β) := Eval.pair x (Eval.pair y z)

theorem trip_eq {x y z a b c : Obj β} : trip x y z = trip a b c ↔ x = a ∧ y = b ∧ z = c := by
  simp only [trip, Eval.pair_eq]

theorem simple_trip {a b c : Γ → Obj β} (x : Simple v a) (y : Simple v b) (z : Simple v c) :
    Simple v (fun w => trip (a w) (b w) (c w)) := simple_pair x (simple_pair y z)

noncomputable def bigKey (q i kind y b time birth index : Obj β) :=
  Eval.pair q (Eval.pair i (Eval.pair kind (Eval.pair y (Eval.pair b (trip time birth index)))))

def bigAt (M q i kind y b time birth index : Obj β) : Prop :=
  Mem (bigKey q i kind y b time birth index) M

theorem bounded_bigAt {M q i k y b t r j : Γ → Obj β}
    (hM : Simple v M) (hq : Simple v q) (hi : Simple v i) (hk : Simple v k) (hy : Simple v y)
    (hb : Simple v b) (ht : Simple v t) (hr : Simple v r) (hj : Simple v j) :
    Bounded Mem v (fun w => bigAt (M w) (q w) (i w) (k w) (y w) (b w) (t w) (r w) (j w)) :=
  (simple_pair hq (simple_pair hi (simple_pair hk
    (simple_pair hy (simple_pair hb (simple_trip ht hr hj)))))).mem hM

namespace Input

variable {U : Γ → Input β} {X : Γ → Obj β}

noncomputable def group (a b c d : Obj β) :=
  Eval.pair (Eval.pair a b) (Eval.pair c d)

noncomputable def pack (u : Input β) : Obj β :=
  let a := group u.bound u.time u.prev u.primary
  let b := group u.reserve u.src u.dst u.cut
  let c := group u.display u.level u.opens u.oldBits
  let d := group u.visits u.births u.columns u.cand
  let e := group u.elig u.big u.archive u.rest
  Eval.pair (Eval.pair a b) (Eval.pair c (Eval.pair d e))

noncomputable def unpack (x : Obj β) : Input β :=
  let a := fst (fst x)
  let b := snd (fst x)
  let c := fst (snd x)
  let d := fst (snd (snd x))
  let e := snd (snd (snd x))
  ⟨fst (fst a), snd (fst a), fst (snd a), snd (snd a),
   fst (fst b), snd (fst b), fst (snd b), snd (snd b),
   fst (fst c), snd (fst c), fst (snd c), snd (snd c),
   fst (fst d), snd (fst d), fst (snd d), snd (snd d),
   fst (fst e), snd (fst e), fst (snd e), snd (snd e)⟩

@[simp] theorem unpack_pack (u : Input β) : unpack u.pack = u := by
  simp only [unpack, pack, group, fst_pair, snd_pair]

structure SimpleFields (v : Scope Γ (Obj β)) (U : Γ → Input β) : Prop where
  bound : Simple v (fun w => (U w).bound)
  time : Simple v (fun w => (U w).time)
  prev : Simple v (fun w => (U w).prev)
  primary : Simple v (fun w => (U w).primary)
  reserve : Simple v (fun w => (U w).reserve)
  src : Simple v (fun w => (U w).src)
  dst : Simple v (fun w => (U w).dst)
  cut : Simple v (fun w => (U w).cut)
  display : Simple v (fun w => (U w).display)
  level : Simple v (fun w => (U w).level)
  opens : Simple v (fun w => (U w).opens)
  oldBits : Simple v (fun w => (U w).oldBits)
  visits : Simple v (fun w => (U w).visits)
  births : Simple v (fun w => (U w).births)
  columns : Simple v (fun w => (U w).columns)
  cand : Simple v (fun w => (U w).cand)
  elig : Simple v (fun w => (U w).elig)
  big : Simple v (fun w => (U w).big)
  archive : Simple v (fun w => (U w).archive)
  rest : Simple v (fun w => (U w).rest)

theorem SimpleFields.lift (a : SimpleFields v U) :
    SimpleFields (Bind v) (fun w => U w.1) :=
  ⟨a.bound.lift, a.time.lift, a.prev.lift, a.primary.lift, a.reserve.lift, a.src.lift,
   a.dst.lift, a.cut.lift, a.display.lift, a.level.lift, a.opens.lift, a.oldBits.lift,
   a.visits.lift, a.births.lift, a.columns.lift, a.cand.lift, a.elig.lift, a.big.lift,
   a.archive.lift, a.rest.lift⟩

theorem simple_unpack (x : Simple v X) : SimpleFields v (fun w => unpack (X w)) := by
  have a := simple_fst (simple_fst x)
  have b := simple_snd (simple_fst x)
  have c := simple_fst (simple_snd x)
  have d := simple_fst (simple_snd (simple_snd x))
  have e := simple_snd (simple_snd (simple_snd x))
  exact ⟨simple_fst (simple_fst a), simple_snd (simple_fst a),
    simple_fst (simple_snd a), simple_snd (simple_snd a),
    simple_fst (simple_fst b), simple_snd (simple_fst b),
    simple_fst (simple_snd b), simple_snd (simple_snd b),
    simple_fst (simple_fst c), simple_snd (simple_fst c),
    simple_fst (simple_snd c), simple_snd (simple_snd c),
    simple_fst (simple_fst d), simple_snd (simple_fst d),
    simple_fst (simple_snd d), simple_snd (simple_snd d),
    simple_fst (simple_fst e), simple_snd (simple_fst e),
    simple_fst (simple_snd e), simple_snd (simple_snd e)⟩

theorem simple_const (u : Input β) : SimpleFields v (fun _ => u) := by
  constructor <;> apply Term.simple <;> apply Term.param

theorem SimpleFields.pack (a : SimpleFields v U) : Simple v (fun w => (U w).pack) := by
  have r := simple_pair (simple_pair a.bound a.time) (simple_pair a.prev a.primary)
  have s := simple_pair (simple_pair a.reserve a.src) (simple_pair a.dst a.cut)
  have t := simple_pair (simple_pair a.display a.level) (simple_pair a.opens a.oldBits)
  have p := simple_pair (simple_pair a.visits a.births) (simple_pair a.columns a.cand)
  have q := simple_pair (simple_pair a.elig a.big) (simple_pair a.archive a.rest)
  exact simple_pair (simple_pair r s) (simple_pair t (simple_pair p q))

def Big (u : Input β) (q i kind y b time birth index : Obj β) : Prop :=
  bigAt u.big q i kind y b time birth index

def Candidate (u : Input β) (y b q : Obj β) : Prop := Mem (trip y b q) u.cand
def Eligible (u : Input β) (y b q : Obj β) : Prop := Mem (trip y b q) u.elig
def Visited (u : Input β) (y b : Obj β) : Prop := Mem (Eval.pair y b) u.visits
def WasBit (u : Input β) (t y b : Obj β) : Prop := Mem (trip t y b) u.oldBits
def Archived (u : Input β) (i q : Obj β) : Prop := Mem (Eval.pair i q) u.archive
def Held (u : Input β) (i q : Obj β) : Prop := Mem (Eval.pair i q) u.rest

end Input
end
end OrdinalRecursion.Long
