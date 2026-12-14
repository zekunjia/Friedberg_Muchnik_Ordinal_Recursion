module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBlockers
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : LiveMap β} {P : Instruction β} {C : Checked β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

open OrderType Issue.Engine
variable {A : Checked β} {R : Step β} {data y : Obj β}
  {D : Machine h l hk E U}

theorem mem_not_zero (h : IsSuccLimit β) (x : Obj β) : ¬Mem x (zeroObj h) := by
  change ¬ x.val ∈ (0 : Ordinal.{u}).toZFSet
  rw [toZFSet_zero]
  exact notMem_empty _

theorem eq_zero_of_none (h : IsSuccLimit β) (none : ∀ x, ¬Mem x Y) : Y = zeroObj h :=
  obj_ext (fun x => iff_of_false (none x) (mem_not_zero h x))

theorem full_of_sub (h : IsSuccLimit β) (l : CofBelow β) (sub : Y.val ⊆ X.val)
    (below : Below X) (e : FullSupport (projectum β) Y) : FullSupport (projectum β) X := by
  have card := projectum_mCardinal h (l.proper h)
  have b : Below Y := fun _ m => below (sub m)
  have g := (longEnough_iff_injection h l b card).mp
    (not_not.mp (fun a => ((not_full_iff h l b).mpr a) e))
  obtain ⟨J, j⟩ := g
  have expand : ∃ H, InjectionTable Y X H := by
    have edge := (Bounded.mem (R := Mem) (@Term.coord (Obj β) 2 0) (.param Y)).conj
      (Bounded.eq (.coord 0) (.coord 1))
    obtain ⟨H, _, t⟩ := internal_relation (X := Y) (Y := X) (E := fun y x => Mem y Y ∧ y = x)
      edge (fun _ _ e => ⟨e.1, e.2 ▸ (show Mem _ X from sub e.1)⟩)
    refine ⟨H, fun x m => ⟨x, sub m, (t _ _).mpr ⟨m, rfl⟩⟩, ?_⟩
    intro x _ y _ a _ b _ p q
    rw [((t _ _).mp p).2, ((t _ _).mp q).2]
  obtain ⟨H, u⟩ := expand
  exact not_not.mp (fun no => (not_full_iff h l below).mp no
    ((longEnough_iff_injection h l below card).mpr (j.compose u)))

namespace Program

variable (p : Program D P R C A)

include p

theorem answer (fix : Fixed h l E U C A z)
    (g : Installed A z n G (record (request data i W ν B) s Y w))
    (reached : Reached h l E A z n G) : Answer h κ E D.Lives z i W ν B s Y := by
  obtain ⟨m, a, u, d, F, size, ok, lim, r, eq, gen, pick⟩ := p.request_info g reached
  have list := (congrArg listField eq).trans list_job
  obtain ⟨req, cnt, _⟩ := fetch_fields D r eq
  have time := (D.starts_info r.1).1
  obtain ⟨V, v, _⟩ := D.values (Eval.pair i z) s time
  have sub : Y.val ⊆ (batch h l F).val :=
    fun _ m => ((pick (objOfMem (y := Y) m)).mp m).1
  have inside (y) (m : Mem y Y) : Mem y (meet W (Issue.live V)) := by
    rw [← req]
    exact (D.batch_pool r v (sub m)).2.1
  refine ⟨time, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ m => (mem_meet.mp (inside _ (show Mem (objOfMem (y := Y) m) Y from m))).1
  · rintro X ⟨V', v', rfl⟩
    rw [v'.unique D.single v]
    exact fun _ m => (mem_meet.mp (inside _ (show Mem (objOfMem (y := Y) m) Y from m))).2
  · have b : Below (batch h l F) := fun _ m =>
      ((mem_batch h l (y := objOfMem (y := batch h l F) m)).mp m).1
    exact fun large => D.batch_small r (full_of_sub h l sub b large)
  · rintro X ⟨V', v', rfl⟩
    rw [v'.unique D.single v]
    have b : Below (meet W (Issue.live V)) :=
      below_domain h l hk.le (fun _ m => ok.2.1 _ (mem_meet.mp m).1)
    rw [not_full_iff h l b]
    constructor
    · intro empty long
      have eligible : Eligible h l (κ := κ) (meet (Issue.request d) (Issue.live V)) (Issue.bound d) := by
        rw [Eligible, ite_eq_left hk, req]
        exact long
      obtain ⟨x, m, free⟩ := free_value p.names fix gen list ok r req cnt size lim
        (D.result_injection r v eligible)
      exact mem_not_zero h x (empty ▸ (pick x).mpr ⟨m, free⟩)
    · intro no
      apply eq_zero_of_none h
      intro y my
      have large := (D.batch_pool r v (sub my)).1
      rw [Eligible, ite_eq_left hk, req] at large
      exact no large
  · intro j b t U _ m q y a yU
    exact ((pick _).mp a).2 ⟨j, b, t, U, m, q, yU⟩
  · intro ne
    obtain ⟨y, my⟩ : ∃ y, Mem y Y := by
      by_contra! none
      exact ne (eq_zero_of_none h none)
    obtain ⟨r, hr, row⟩ := D.batch_row hk r (sub my)
    exact ⟨r, hr, fun _ m => row _ (sub m)⟩

theorem solution (fix : Fixed h l E U C A z) :
    Solution h l κ E D.Lives P z (D.A z) (Installed A z) := by
  exact ⟨D.live_map,
    (installed_rejection h p.finish).apply (.param z) (.coord 0) (.coord 1) (.coord 2),
    fun _ _ _ _ => installed_single p.finish,
    installed_rule h p.names p.finish z,
    p.step z, fun _ _ _ => p.shape,
    fun _ _ _ _ _ _ _ _ _ _ hn g a => p.answer fix a ⟨hn, g⟩,
    D.A_native z, fun _ _ => D.oracle_below, fun i _ => p.account fix i⟩

end Program

theorem uniform (h : IsSuccLimit β) (l : CofBelow β) (hk : κ < projectum β)
    (e : Presentation E) :
    ∃ L, Live h κ L ∧ ∀ P, Strict P → ∃ z A M, Solution h l κ E L P z A M := by
  have univ := universalTable_spec h
  obtain ⟨D⟩ := Issue.Engine.exists_engine h l hk.le (Issue.event_family h l hk.le e)
    (FixedPoint.native h univ)
  refine ⟨D.Lives, D.live_map, ?_⟩
  intro P p
  obtain ⟨R, C, A, prog⟩ := program_exists (hk := hk) D e p
  obtain ⟨z, f⟩ := FixedPoint.fixed h univ (release_native h l e prog.propose prog.finish)
  exact ⟨z, _, _, prog.solution f⟩

theorem realize (h : IsSuccLimit β) (l : CofBelow β) (hk : κ < projectum β)
    (e : Presentation E) (p : Strict P) :
    ∃ L z A M, Solution h l κ E L P z A M := by
  obtain ⟨L, _, a⟩ := uniform h l hk e
  exact ⟨L, a P p⟩

end

end OrdinalRecursion.Single
