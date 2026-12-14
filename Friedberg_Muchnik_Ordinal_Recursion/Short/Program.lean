module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Reserve

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {E : Obj β → Obj β → Prop} (B : Base h l)

def Program (E : Obj β → Obj β → Prop) : ObjRel4 β := fun _ n H C =>
  Mem n (domain h l) ∧ ∃ G k r, View h l E (Project h l) n H G ∧ Key B E n k ∧
    Mark h l n G r ∧ (PrimaryAt B E n H G k r C ∨ (B.Off n ∧ Rest h l n G k r C))

theorem program_strict (p : Presentation E) : Single.Strict (Program B E) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  constructor
  · have x := @Term.coord (Obj β) 4
    have g := Term.last (v := coords (α := Obj β) 4)
    have k := Term.last (v := Bind (coords (α := Obj β) 4))
    have r := Term.last (v := Bind (Bind (coords (α := Obj β) 4)))
    have n := (x 1).lift.lift.lift
    have H := (x 2).lift.lift.lift
    have C := (x 3).lift.lift.lift
    have a := (view_strict h l p (projection h l)).apply n H g.lift.lift
    have b := (key_test B p).apply n k.lift
    have c := mark_test h l n g.lift.lift r
    have d := primary_test B p n H g.lift.lift k.lift r C
    have f := B.off_test.apply n
    have u := rest_test h l n g.lift.lift k.lift r C
    exact (SigmaOne.strict (.matrix (.mem (x 1) (.param (domain h l))))).conj
      (a.conj (b.conj ((SigmaOne.strict (.matrix c)).conj (d.disj (f.conj u.strict))))).ex.ex.ex
  · rintro _ n H C D ⟨m, G, k, r, v, a, b, x⟩ ⟨_, G', k', r', v', a', b', y⟩
    obtain ⟨t, rfl⟩ := (in_domain h l).1 m
    obtain rfl := v.unique h l p (projection h l) v'
    obtain rfl := (p.inverse _).unique ((key_iff B _ _).1 a) ((key_iff B _ _).1 a')
    obtain rfl := Minimum.unique h l b b'
    rcases x with x | ⟨off, x⟩ <;> rcases y with y | ⟨off', y⟩
    · exact primary_unique B p x y
    · exact ((B.off_iff _).1 off' ((primary_iff B).1 x).1).elim
    · exact ((B.off_iff _).1 off ((primary_iff B).1 y).1).elim
    · exact x.unique h l y

variable {t : StrictCofinalityIndex β} {H G C z : Obj β} {L : ObjRel4 β}

theorem view_functional (p : Presentation E)
    (v : View h l E (Project h l) (obj h t) H G) : Functional G := by
  intro i m u a b
  obtain ⟨x, e⟩ := v.prior h l p (v.2.1.1.row a).1
  exact (projection h l).single _ _ _ (v.value h l e a) (v.value h l e b)

theorem program_exists (p : Presentation E) (z : Obj β)
    (v : View h l E (Project h l) (obj h t) H G) : ∃ C, Program B E z (obj h t) H C := by
  obtain ⟨k, g, _⟩ := p.inverse (selectThin B t)
  obtain ⟨r, a⟩ := mark_exists h l t G
  by_cases b : B.Primary t
  · obtain ⟨C, m⟩ := primary_exists B p b H G k r
    exact ⟨C, in_dom h l t, G, k, r, v, (key_iff B _ _).2 g, a, .inl m⟩
  · obtain ⟨C, m⟩ := rest_exists h l t G k r
    exact ⟨C, in_dom h l t, G, k, r, v, (key_iff B _ _).2 g, a, .inr ⟨(B.off_iff t).2 b, m⟩⟩

theorem program_legal (p : Presentation E) (live : Live h (kappa β) L)
    (v : View h l E (Project h l) (obj h t) H G)
    (arch : ∀ x m, RowAt G x m → Archived h l E L z m)
    (a : Program B E z (obj h t) H C) : Legal h (kappa β) E L z C := by
  obtain ⟨_, J, k, r, u, d, _, f⟩ := a
  obtain rfl := u.unique h l p (projection h l) v
  have g := view_functional p u
  have key := d.thin B
  rcases f with main | ⟨_, ⟨_, rfl⟩ | ⟨w, e, b⟩⟩
  · obtain ⟨_, _, _, _, _, ⟨_, i⟩ | ⟨_, rfl⟩⟩ := (primary_iff B).1 main
    · obtain ⟨_, b, rfl⟩ := (issue_iff h l).1 i
      exact b.legal h l p live g (obj_cut h _) key (bit_mem h _) ((tail_eq h l _ _).region h) arch
    · exact Legal.blank _ _ _ _ _ _
  · exact Legal.blank _ _ _ _ _ _
  · obtain ⟨n, _, rfl, _⟩ := (pending_iff h l _ _ _).1 e
    obtain ⟨_, a, rfl⟩ := (issue_iff h l).1 ((reserve_iff h l).1 b)
    refine a.legal h l p live g (obj_cut h _) key (bit_mem h _) ?_ arch
    intro x hx
    exact ⟨_, (mem_slice h l (kappa_lt_projectum h l).le).1 hx |>.2, .inl rfl⟩

end OrdinalRecursion.Short
