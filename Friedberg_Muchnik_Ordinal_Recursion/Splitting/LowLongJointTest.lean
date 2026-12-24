module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongForecast
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongPayments
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority Chart Addresses

universe u

namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n m : StrictCofinalityIndex β} {b r P w : Obj β}

private def Issued (P r : Obj β) :=
  ∃ n X, d.record n X ∧ d.C.Active (size (saved X)) r ∧ d.C.L.Code r ∧
    d.C.D.Read l (shown (saved X)) (d.C.L.key r) P ∧ d.C.Agreed (saved X) r

private def Check (P N r : Obj β) := d.Issued P r ∧ negative (diagonal h) N

private noncomputable def support (r : Obj β) := d.C.area (zeroObj h) r

private theorem check_strict : Strict3 Mem d.Check := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 3
  have p := (Term.last (v := coords (α := Obj β) 3)).lift
  have x := Term.last (v := Bind (coords (α := Obj β) 3))
  have f := simple_saved x.simple
  have r := (c 2).lift.lift.simple
  have v := d.C.active_test (ss f) r
  have u := d.C.L.code_bounded r
  have m := d.C.D.read_test l (st f) (d.C.L.simple_key r) (c 0).lift.lift.simple
  have a := d.C.agreed_test f r
  have z := (SigmaOne.matrix v).conj ((SigmaOne.matrix u).conj (m.conj (.matrix a)))
  exact ((d.strict.apply p x).conj z.strict).ex.ex.conj
    ((strict_negative (diagonal_native h)).apply (c 1))

private theorem support_native : Native2 Mem (fun x y => d.support x = y) := by
  have a := (@Term.coord (Obj β) 2 0).simple
  have f := (Term.param (v := coords (α := Obj β) 2) (zeroObj h)).simple
  exact .matrix ((d.C.simple_region (sv f) a a (sn f)).eq (Term.coord 1).simple)

private theorem issued_iff :
    d.Issued P r ↔ ∃ n, d.Active n r ∧ d.C.L.Code r ∧ d.Reads n (d.C.L.key r) P ∧
      d.C.Agreed (d.f n) r := by
  constructor
  · rintro ⟨i,X,v,g⟩
    obtain ⟨n,rfl,rfl⟩ := d.read v
    rw [d.saved_entry] at g
    exact ⟨n,g⟩
  rintro ⟨n,u⟩
  exact ⟨_,_,d.installed n,by rw [d.saved_entry]; exact u⟩

private theorem agreed_later (p : d.Active n r) (c : d.C.L.Code r)
    (u : d.C.Agreed (d.f n) r) (v : ∀ t, ¬ d.Action t r) (e : n ≤ m) :
    d.C.Agreed (d.f m) r := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    refine (d.agreed_iff (d.active_mono e p)).mpr ?_
    intro a q j y w
    obtain ⟨t,rfl⟩ := of_cut h ((obj_cut h m).of_mem y)
    rcases lt_or_ge t n with z|z
    · exact (d.agreed_iff p).mp u a q _ ((obj_mem h _ _).mpr z) w
    by_contra no
    have f := d.active_mono z p
    exact v t ((d.triggered f c).mpr
      ⟨(d.agreed_iff f).mp (ih t ((obj_mem h _ _).mp y) z),.inl (fun g => no (g a q w))⟩)

private theorem true_of_no_action (u : d.Issued P r) (v : ∀ t, ¬ d.Action t r) :
    positive (diagonal h) P := by
  obtain ⟨n,p,c,f,g⟩ := d.issued_iff.mp u
  intro y m
  by_contra no
  obtain ⟨q,j⟩ := d.C.D.listing.onto y
  obtain ⟨t,k⟩ := d.visible j
  have e : n ≤ max n t := le_max_left _ _
  have a := d.active_mono e p
  have b := d.agreed_later p c g v e
  exact v _ (.inr ⟨a,c,b,.inr ((d.error a).mpr
    ⟨P,q,y,d.persists e f,k _ (le_max_right _ _),m,no⟩)⟩)

private theorem no_action_of_row (v : d.C.L.Valid r) (c : d.C.L.Code r)
    (p : ∀ i, positive (d.A (boolObj h i)) (d.support r)) (n : StrictCofinalityIndex β) :
    ¬ d.Action n r := by
  intro a
  have m : ∀ w, Row h (projectum β) w (d.C.number r) → Mem w (d.C.area (d.f n) r) :=
    fun _ => (d.C.mem_row v c).mpr
  apply d.paid a (d.F.large _ _ _ _ _ (d.C.numbered v) m)
  have e : ∃ i, d.C.side r (obj h n) = boolObj h i := by
    simp only [Chart.side,Long.branch,c,↓reduceIte]
    split
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  obtain ⟨i,eq⟩ := e
  rw [eq]
  exact fun _ m => p i _ ((d.C.mem_row v c).mpr ((d.C.mem_row v c).mp m))

private def Matches (r : Obj β) :=
  ∀ a t, Mem a (d.C.L.pred r) → (d.C.L.Vote r a (obj h t) ↔ d.Vote t a)

private theorem survives (u : positive (diagonal h) P) (k : d.C.D.entry (d.C.L.key r) P)
    (g : d.Matches r) (v : d.C.L.Valid r)
    (t : d.Action n b) (e : Mem w (d.C.area (d.f n) b))
    (m : Row h (projectum β) w (d.C.number r)) : False := by
  have a := (d.C.overlaps v e m).2.2
  rcases t with hit|cancel
  · have notCode : ¬ d.C.L.Code b := by
      obtain ⟨_,_,_,s,_⟩ := hit.1
      rcases s with ⟨_,x⟩|⟨_,x⟩
      · exact (d.C.L.exclusive _ _ x).1
      exact (d.C.L.exclusive _ _ x).1
    have adm := (a.resolve_left fun f => notCode f.1).2
    apply hit.2.1
    apply (g b n adm.1).mp
    rw [← d.time]
    exact adm.2.1
  · have z := (a.resolve_right fun f => f.1 cancel.2.1).2
    subst b
    rcases cancel.2.2.2 with no|err
    · apply no
      intro a f _ s
      rw [d.time]
      exact (g a n f).mpr s
    obtain ⟨Q,_,y,s,_,z,no⟩ := (d.error cancel.1).mp err
    obtain rfl := d.C.D.listing.single _ _ _ k (d.sound s)
    exact no (u y z)

private theorem intact (u : positive (diagonal h) P) (k : d.C.D.entry (d.C.L.key r) P)
    (g : d.Matches r) (c : d.C.L.Code r) (v : d.C.L.Valid r) (i : Bool) :
    positive (d.A (boolObj h i)) (d.support r) := by
  intro w m
  by_contra no
  have z := d.C.domain m
  have y := (d.solution.account _ _ (RegularMatch.within z)).mp no
  obtain ⟨j,X,p,e⟩ := y.resolve_left (domain_not_one z)
  obtain ⟨n,rfl,rfl⟩ := d.read p
  obtain ⟨b,t,_,f⟩ := d.omission e
  exact d.survives u k g v t f ((d.C.mem_row v c).mp m)

theorem exists_joint_test : ∃ L R, Strict3 Mem L ∧ Native2 Mem (fun x y => R x = y) ∧
    JointTest (diagonal h) (fun i => d.A (boolObj h i)) L R := by
  refine ⟨d.Check,d.support,d.check_strict,d.support_native,?_⟩
  intro P N
  constructor
  · rintro ⟨p,u⟩
    obtain ⟨r,v,c,k,a⟩ := d.correct_code P
    have g : d.Matches r := fun b t f => (a b _ f (obj_cut h t)).trans d.v_iff
    obtain ⟨t,y⟩ := d.active v
    obtain ⟨s,z⟩ := d.visible k
    have f := y (max t s) (le_max_left _ _)
    have i := (d.agreed_iff f).mpr fun b m j e =>
      (a b j m ((obj_cut h _).of_mem e)).mpr
    exact ⟨r,⟨d.issued_iff.mpr ⟨_,f,c,z _ (le_max_right _ _),i⟩,u⟩,
      d.intact p k g c v false,d.intact p k g c v true⟩
  rintro ⟨r,⟨a,u⟩,p,q⟩
  obtain ⟨_,f,c,_⟩ := d.issued_iff.mp a
  refine ⟨d.true_of_no_action a (d.no_action_of_row f.1 c ?_),u⟩
  rintro (_|_)
  · exact p
  exact q

end Run
end OrdinalRecursion.Splitting.LowLong
