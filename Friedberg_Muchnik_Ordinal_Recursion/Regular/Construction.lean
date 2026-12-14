module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Greedy
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Proposals

@[expose] public section

namespace OrdinalRecursion.Regular.Setting

open Ordinal Order ZFSet Greedy
open High (snd snd_pair)

universe u
variable {β : Ordinal.{u}}

noncomputable section

variable (s : Setting β)

def Offers (L H A : Obj β) : Prop :=
  (∀ r, Mem r A → Mem r (pool s.h s.projectum_lt) ∧ s.Ready L H r) ∧
    ∀ r, Mem r (pool s.h s.projectum_lt) → s.Ready L H r → Mem r A

theorem Offers.mem_iff {s : Setting β} {L H A r : Obj β} (a : s.Offers L H A) :
    Mem r A ↔ Mem r (pool s.h s.projectum_lt) ∧ s.Ready L H r :=
  ⟨a.1 r, fun w => a.2 r w.1 w.2⟩

theorem Offers.rank {s : Setting β} {L H A : Obj β} (a : s.Offers L H A) :
    InjectionTable A (point s.h s.projectum_lt) s.R :=
  ⟨fun r hr => s.rank.1 r (a.1 _ hr).1,
    fun x hx y hy => s.rank.2 x (a.1 _ hx).1 y (a.1 _ hy).1⟩

theorem offers (L H : Obj β) : ∃ A, s.Offers L H A := by
  obtain ⟨A, e⟩ := Bounded.separate (p := s.Ready L H)
    (s.bounded_ready (Term.param L).simple (Term.param H).simple (Term.coord 0).simple)
    (pool s.h s.projectum_lt)
  exact ⟨A, fun r => (e r).mp, fun r m t => (e r).mpr ⟨m, t⟩⟩

theorem bounded_offers {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {L H A : Γ → Obj β}
    (l : Simple v L) (g : Simple v H) (a : Simple v A) :
    Bounded Mem v (fun w => s.Offers (L w) (H w) (A w)) := by
  have b := s.bounded_ready l.lift g.lift Term.last.simple
  have T := (Term.param (v := v) (pool s.h s.projectum_lt)).simple
  exact (a.ball ((Term.last.simple.mem T.lift).conj b)).conj
    (T.ball (b.implies (Term.last.simple.mem a.lift)))

def Rule : ObjRel4 β := fun _ i H M =>
  ∃ L, s.V i L ∧ ∃ A B, s.Offers L H A ∧ Run s.h Conflict A (point s.h s.projectum_lt) s.R B M

theorem rule_native : Native4 Mem s.Rule := by
  have t := @Term.coord (Obj β) 4
  have L := Term.last (v := coords (α := Obj β) 4)
  have A := Term.last (v := Bind (coords (α := Obj β) 4))
  have off := s.bounded_offers L.lift.lift.simple (t 2).lift.lift.lift.simple A.lift.simple
  have g := local_conflict.bounded_run s.h A.lift (.param (point s.h s.projectum_lt)) (.param s.R)
    .last (t 3).lift.lift.lift
  exact ((s.stages.native.apply (t 1).lift L).conj (SigmaOne.matrix (off.conj g)).ex.ex).ex

theorem single : NativeRun.Single s.Rule := by
  rintro _ i H _ M N ⟨L, a, A, B, p, f⟩ ⟨L', b, C, D, q, g⟩
  obtain rfl := (s.stages.total _ (s.stages.domain _ _ a)).unique a b
  have ac : A = C := obj_ext fun _ => p.mem_iff.trans q.mem_iff.symm
  subst C
  obtain rfl := f.1.unique s.h _ g.1
  exact obj_ext fun _ => (f.mem_iff s.h).trans (g.mem_iff s.h).symm

theorem total : NativeRun.Total s.Rule := by
  intro _ i H valid
  obtain ⟨L, a, _⟩ := s.stages.total i valid.2.1
  obtain ⟨A, p⟩ := s.offers L H
  obtain ⟨B, M, g⟩ := selection s.h s.hc s.projectum_lt local_conflict A s.R
  exact ⟨M, L, a, A, B, p, g⟩

def Number (t : CofinalityIndex β) := point s.h (t.property.trans_le (sigmaOneCof_le s.h))

theorem number_cut (t : CofinalityIndex β) : Cut (sigmaOneCof β) (s.Number t) :=
  (cut_point s.h _).2 t.property

theorem number_mem {t u : CofinalityIndex β} : Mem (s.Number t) (s.Number u) ↔ t < u :=
  point_mem s.h _ _

theorem number_of_cut {x : Obj β} (m : Cut (sigmaOneCof β) x) : ∃ t, x = s.Number t := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff s.h (sigmaOneCof_le s.h) x).1 m
  exact ⟨⟨a, ha⟩, rfl⟩

def Value := NativeRun.Value s.Rule (zeroObj s.h)
def Valid := NativeRun.Valid s.Rule (zeroObj s.h)

theorem value_native : Native2 Mem s.Value :=
  (NativeRun.value_native s.h s.rule_native).apply (.param (zeroObj s.h)) (.coord 0) (.coord 1)

theorem value_total : TotalOn (sigmaOneCof β) s.Value :=
  NativeRun.values s.h s.rule_native s.single s.total _

theorem valid_total : TotalOn (sigmaOneCof β) s.Valid :=
  NativeRun.histories s.h s.rule_native s.single s.total _

def marks (t : CofinalityIndex β) := (s.value_total _ (s.number_cut t)).choose
def history (t : CofinalityIndex β) := (s.valid_total _ (s.number_cut t)).choose
def zone (t : CofinalityIndex β) := (s.stages.total _ (s.number_cut t)).choose

theorem value (t : CofinalityIndex β) : s.Value (s.Number t) (s.marks t) :=
  (s.value_total _ (s.number_cut t)).choose_spec.1

theorem valid (t : CofinalityIndex β) : s.Valid (s.Number t) (s.history t) :=
  (s.valid_total _ (s.number_cut t)).choose_spec.1

theorem visible (t : CofinalityIndex β) : s.V (s.Number t) (s.zone t) :=
  (s.stages.total _ (s.number_cut t)).choose_spec.1

theorem covers (x : Obj β) : ∃ t, ∀ u ≥ t, Mem x (s.zone u) := by
  obtain ⟨i, L, q, m⟩ := s.stages.covers x
  obtain ⟨t, rfl⟩ := s.number_of_cut (s.stages.domain _ _ q)
  obtain rfl := (s.stages.total _ (s.number_cut t)).unique q (s.visible t)
  refine ⟨t, fun u hu => ?_⟩
  rcases hu.eq_or_lt with rfl | lt
  · exact m
  · exact s.stages.increasing _ _ _ _ (s.visible _) (s.visible _) (s.number_mem.mpr lt) m

theorem step (t : CofinalityIndex β) : ∃ A B, s.Offers (s.zone t) (s.history t) A ∧
    Run s.h Conflict A (point s.h s.projectum_lt) s.R B (s.marks t) := by
  obtain ⟨H, a, L, b, q⟩ := s.value t
  obtain rfl := (s.valid_total _ (s.number_cut t)).unique a (s.valid t)
  obtain rfl := (s.stages.total _ (s.number_cut t)).unique b (s.visible t)
  exact q

theorem past {t : CofinalityIndex β} {a : Obj β} :
    Mem a (s.history t) ↔ ∃ u < t, a = Eval.pair (s.Number u) (s.marks u) := by
  rw [show Mem a (s.history t) ↔ _ from NativeRun.Valid.exact s.single (s.valid t) a]
  constructor
  · rintro ⟨i, hi, M, m, rfl⟩
    obtain ⟨u, rfl⟩ := s.number_of_cut ((isOrdinal_toZFSet _).isTransitive.mem_trans hi
      (s.number_cut t))
    obtain rfl := (s.value_total _ (s.number_cut u)).unique m (s.value u)
    exact ⟨u, s.number_mem.mp hi, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, s.number_mem.mpr hu, _, s.value u, rfl⟩

theorem ready {t : CofinalityIndex β} {r : Obj β} (hr : Mem r (s.marks t)) :
    s.Ready (s.zone t) (s.history t) r := by
  obtain ⟨_, _, off, g⟩ := s.step t
  exact (off.1 r ((g.mem_iff s.h).1 hr).1).2

theorem independent {t : CofinalityIndex β} {r a : Obj β} (hr : Mem r (s.marks t))
    (ha : Mem a (s.marks t)) (c : Conflict r a) : r = a := by
  obtain ⟨_, _, off, g⟩ := s.step t
  exact g.independent s.h s.projectum_lt off.rank conflict_symm hr ha c

theorem maximal {t : CofinalityIndex β} {r : Obj β} (m : r.val ∈ S (projectum β))
    (e : s.Ready (s.zone t) (s.history t) r) : ∃ a, Mem a (s.marks t) ∧ Conflict r a := by
  obtain ⟨_, _, off, g⟩ := s.step t
  have rA := off.2 r m e
  obtain ⟨i, hi, q⟩ := off.rank.1 r rA
  by_cases hr : Mem r (s.marks t)
  · exact ⟨r, hr, rfl, .inl rfl⟩
  · obtain ⟨a, ha, _, _, _, c⟩ := g.excluded s.h (isOrdinal_toZFSet _) off.rank rA hi q hr
    exact ⟨a, ha, c⟩

end

end OrdinalRecursion.Regular.Setting

end
