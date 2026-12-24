module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongProgramsSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChecks

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong.Chart

open Order Ordinal High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z u w : Γ → Obj β}
  {f b t q r W U : Obj β}

variable (d : Chart h l)

private noncomputable def label (x : Obj β) := d.read (fst x) (fst (snd x))

private def Select (f b t q W : Obj β) :=
  (t = zeroObj h ∧ W = d.area f b) ∨
  (t ≠ zeroObj h ∧ ∃ Y, d.D.Read l (shown f) q Y ∧ W = meet (d.area f b) (fst Y))

private def Request (B j r i W : Obj β) :=
  Cut (projectum β) (size (snd B)) ∧
  ∃ x, Mem x (Long.Box 3 (size (snd B))) ∧ j = packBox h l 3 x ∧
    d.Action (snd B) r (d.label x) ∧ i = d.side (d.label x) (now (snd B)) ∧
    d.Select (snd B) (d.label x) (fst (snd (snd x))) (snd (snd (snd x))) W

private def Restrain (B j r i W : Obj β) :=
  Cut (projectum β) (size (snd B)) ∧ Mem i (Decision.two h) ∧
  ∃ x Y, Mem x (Long.Box 3 (size (snd B))) ∧ j = packBox h l 3 x ∧ i = fst x ∧
    d.Protect (snd B) r i (snd (snd (snd x))) ∧
    d.D.Read l (shown (snd B)) (snd (snd (snd x))) Y ∧ W = fst Y

private theorem select_test (p : Simple v x) (a : Simple v y) (s : Simple v z)
    (m : Simple v u) (b : Simple v w) :
    SigmaOne Mem v (fun g => d.Select (x g) (y g) (z g) (u g) (w g)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := s.eq (Term.param (zeroObj h)).simple
  have ar := d.simple_region (sv p) a a (sn p)
  exact (SigmaOne.matrix (t.conj (b.eq ar))).disj
    ((SigmaOne.matrix t.neg).conj
      (((d.D.read_test l (st p.lift) m.lift Term.last.simple).conj
        (.matrix (b.lift.eq (ar.lift.meet (simple_fst Term.last.simple))))).ex))

private theorem native_request : Native5 Mem d.Request := by
  have c := @Term.coord (Obj β) 5
  have x := (Term.last (v := coords (α := Obj β) 5)).simple
  have a := d.sr (simple_fst x) (simple_fst (simple_snd x))
  have g := simple_snd (c 0).simple
  have p := d.action_test g.lift (c 2).lift.simple a
  have i := (c 3).lift.simple.eq (d.simple_side a (sn g.lift))
  have t := simple_snd (simple_snd x)
  have m := (x.mem (Long.simple_box 3 (ss g.lift)))
  have j := (c 1).lift.simple.eq (simple_packBox h l 3 x)
  have k := d.select_test g.lift a (simple_fst t) (simple_snd t) (c 4).lift.simple
  exact (SigmaOne.matrix (Long.simple_cut h (projectum_le h) (ss g))).conj
    (((SigmaOne.matrix m).conj ((SigmaOne.matrix j).conj
      ((SigmaOne.matrix p).conj ((SigmaOne.matrix i).conj k)))).ex)

private theorem native_restrain : Native5 Mem d.Restrain := by
  have c := @Term.coord (Obj β) 5
  have x := (Term.last (v := coords (α := Obj β) 5)).lift.simple
  have g := simple_snd (c 0).simple
  have m := x.mem (Long.simple_box 3 (ss g.lift.lift))
  have j := (c 1).lift.lift.simple.eq (simple_packBox h l 3 x)
  have i := (c 3).lift.lift.simple.eq (simple_fst x)
  have q := simple_snd (simple_snd (simple_snd x))
  have p := d.protect_test g.lift.lift (c 2).lift.lift.simple (c 3).lift.lift.simple q
  have k := d.D.read_test l (st g.lift.lift) q Term.last.simple
  have a := (c 4).lift.lift.simple.eq (simple_fst Term.last.simple)
  exact (SigmaOne.matrix (Long.simple_cut h (projectum_le h) (ss g))).conj
    ((SigmaOne.matrix ((c 3).simple.mem (Term.param _).simple)).conj
      (((SigmaOne.matrix m).conj ((SigmaOne.matrix j).conj ((SigmaOne.matrix i).conj
        ((SigmaOne.matrix p).conj (k.conj (.matrix a)))))).ex.ex))

private theorem select_unique (p : d.Select f b t q W) (a : d.Select f b t q U) : W = U := by
  rcases p with ⟨m,rfl⟩|⟨m,Y,n,rfl⟩ <;> rcases a with ⟨g,rfl⟩|⟨g,Z,s,rfl⟩
  · rfl
  · exact (g m).elim
  · exact (m g).elim
  · rw [d.D.unique l n s]

private theorem select_bound (p : d.Select f b t q W) : ∀ y, Mem y W → Mem y (d.area f b) := by
  rcases p with ⟨_,rfl⟩|⟨_,_,_,rfl⟩
  · exact fun _ m => m
  exact fun _ m => (mem_meet.mp m).1

private theorem bit_two (h : IsSuccLimit β) (i : Bool) : Mem (boolObj h i) (Decision.two h) := by
  cases i
  · exact Decision.zero_mem_two h
  exact Decision.one_mem_two h

private theorem action_side (b n : Obj β) : Mem (d.side b n) (Decision.two h) := by
  unfold side Long.branch
  split
  · split
    · exact Decision.one_mem_two h
    exact Decision.zero_mem_two h
  obtain ⟨i,e⟩ := has_turn h l n
  rw [e]
  exact bit_two h i

private theorem batch : Batch.Programs h d.Request d.Restrain (fun _ _ _ => False) := by
  refine ⟨d.native_request, d.native_restrain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SigmaOne.matrix (Bounded.mem (Term.coord 0) (Term.coord 0))).congr
      (fun w => iff_false_intro (irreflexive (w 0)))
  · rintro B j r i W k U _ _ _ ⟨c,x,m,rfl,_,rfl,p⟩ ⟨_,y,n,e,_,rfl,q⟩
    obtain rfl := packBox_inj h l 3 c m n e
    exact ⟨rfl,d.select_unique p q⟩
  · rintro B j r i W k U _ _ _ ⟨c,_,x,Y,m,rfl,rfl,_,p,rfl⟩ ⟨_,_,y,Z,n,e,rfl,_,q,rfl⟩
    obtain rfl := packBox_inj h l 3 c m n e
    rw [d.D.unique l p q]
    exact ⟨rfl,rfl⟩
  · exact fun _ _ _ _ _ _ v => False.elim v
  · rintro B j r i W _ _ _ ⟨_,x,_,_,_,rfl,p⟩
    exact ⟨d.action_side _ _,fun y m => d.domain (d.select_bound p y m)⟩
  · exact fun _ _ _ _ _ _ _ _ p => p.2.1

private theorem slot_mem {a z : Obj β}
    (m : Mem a (size f)) (n : Mem z (size f)) (x : Mem t (size f)) (y : Mem q (size f)) :
    Mem (quadruple a z t q) (Long.Box 3 (size f)) :=
  productObj_iff.mpr ⟨_,_,rfl,m,productObj_iff.mpr ⟨_,_,rfl,n,productObj_iff.mpr ⟨_,_,rfl,x,y⟩⟩⟩

private theorem request_slot (c : Cut (Batch.width β) (size f)) (p : d.Action f r b)
    (m : Mem t (size f)) (n : Mem q (size f)) (a : d.Select f b t q W) :
    ∃ j, Mem j (boxBound h l 3 (size f)) ∧
      d.Request (launch h l f) j r (d.side b (now f)) W := by
  have z : d.Active (size f) b := by
    rcases p with ⟨⟨_,_,u⟩,_⟩|v
    · exact u.1
    exact v.1
  have x := slot_mem z.2.1 z.2.2 m n
  have small := Long.slots_small h c
  refine ⟨_,packBox_mem h l 3 small x,?_⟩
  rw [Request,launch,snd_pair]
  refine ⟨small,_,x,rfl,?_⟩
  simp only [label,quadruple,fst_pair,snd_pair,d.recover b z.1]
  exact ⟨p,trivial,a⟩

theorem programs : ∃ rq rs, d.Programs rq rs := by
  refine ⟨d.Request,d.Restrain,d.batch,?_,?_,?_,?_⟩
  · intro f r b c m p
    exact d.request_slot c p (m false) (m false) (.inl ⟨rfl,rfl⟩)
  · intro f r b q Y c m p n a
    exact d.request_slot c p (m true) n (.inr ⟨Ne.symm (zero_ne_one h),Y,a,rfl⟩)
  · intro f r j i W u
    rw [Request,launch,snd_pair] at u
    obtain ⟨_,x,_,_,p,e,a⟩ := u
    exact ⟨_,p,e,d.select_bound a⟩
  · intro f r i q Y c m p n a
    have x := slot_mem (m i) (m i) (m i) n
    have small := Long.slots_small h c
    refine ⟨_,packBox_mem h l 3 small x,?_⟩
    rw [Restrain,launch,snd_pair]
    refine ⟨small,bit_two h i,_,Y,x,rfl,?_⟩
    simp only [quadruple,fst_pair,snd_pair]
    exact ⟨trivial,p,a,trivial⟩

end OrdinalRecursion.Splitting.LowLong.Chart
