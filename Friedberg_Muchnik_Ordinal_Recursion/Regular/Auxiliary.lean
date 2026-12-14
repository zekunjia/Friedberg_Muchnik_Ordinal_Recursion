module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Admissible
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Quiet

@[expose] public section

namespace OrdinalRecursion.Regular.Setting

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}} {D U k r : Obj β} {i : Bool} {t : CofinalityIndex β}
variable (s : Setting β)

theorem auxiliary_selected (d : s.Calm D) (n : s.names k U)
    (m : Mem r (s.marks t)) (e : High.field 0 r = D)
    (b : High.field 1 r = key s.h false i k (zeroObj s.h)) :
    (∃ x, Mem x U ∧ s.Output i x) ∧ (∃ y, Mem y U ∧ ¬ s.Output i y) := by
  obtain ⟨a, _, w, _, j, p | p⟩ := (s.ready m).2.2
  · obtain ⟨_, rfl, eq, _⟩ := (key_eq s.h).mp (p.1.symm.trans b)
    have name := (s.named _ _).mpr ⟨_, w⟩
    rw [eq] at name
    have u := s.list.single _ _ _ name n
    obtain ⟨_, ⟨x, ax, hx⟩, y, by', hy⟩ := p
    rw [u] at hx hy
    exact ⟨⟨x, hx, d.added m e ax⟩, y, hy, d.kept m e by'⟩
  · exact (Ne.symm Bool.false_ne_true ((key_eq s.h).mp (p.1.symm.trans b)).1).elim

theorem auxiliary (U : Obj β) (i : Bool)
    (mono : (∀ x, Mem x U → s.Output i x) ∨ (∀ x, Mem x U → ¬ s.Output i x)) :
    ∃ t T, Cut (projectum β) T ∧
      ∀ x, Mem x U → Cut (projectum β) x → ¬ Already (s.history t) i x → Mem x T := by
  obtain ⟨k, n⟩ := s.list.onto U
  have ck := s.list.domain _ _ n
  obtain ⟨D, d, kd⟩ := s.calm_above ck
  obtain ⟨T, u, dt, bound⟩ := s.extent_bound d.1
  obtain ⟨w, hw⟩ := (s.named k U).mp n
  let z := zeroObj s.h
  let a := ticket k U w z z z z z
  obtain ⟨ka, ua, wa, _⟩ := ticket_fields k U w z z z z z
  obtain ⟨t, visible⟩ := s.covers a
  have av := visible t le_rfl
  by_contra bad
  have next (b : Obj β) (cb : Cut (projectum β) b) :
      ∃ x, Mem x U ∧ Cut (projectum β) x ∧ Mem b x ∧ ¬ Already (s.history t) i x := by
    obtain ⟨y, cy, by', _⟩ := above s.h cb cb
    by_contra no
    refine bad ⟨t, y, cy, fun x hx cx miss => ?_⟩
    rcases compare s.h cb cx with lt | eq | gt
    · exact (no ⟨x, hx, cx, lt, miss⟩).elim
    · exact eq ▸ by'
    · exact cut_trans cy gt by'
  obtain ⟨x, hx, cx, tx, _⟩ := next T u
  obtain ⟨y, hy, cy, xy, miss⟩ := next x cx
  obtain ⟨b, cb, xb, yb⟩ := above s.h cx cy
  let A := (ops s.h).singleton x
  let C := (ops s.h).singleton y
  let N := (ops s.h).empty
  have ty := cut_trans cy tx xy
  have valid : Fits D b A C := by
    constructor
    · intro v hv
      obtain rfl := ((ops s.h).singleton_spec v x).mp hv
      refine ⟨cut_trans cx dt tx, xb, ?_⟩
      intro eq
      obtain rfl := ((ops s.h).singleton_spec _ y).mp eq
      exact High.irreflexive _ xy
    · intro v hv
      obtain rfl := ((ops s.h).singleton_spec v y).mp hv
      exact ⟨cut_trans cy dt ty, yb⟩
  have empty : Fits D b N N :=
    ⟨fun v hv => ((ops s.h).empty_spec v hv).elim, fun v hv => ((ops s.h).empty_spec v hv).elim⟩
  have l := projectum_limit s.h
  have small := key_small s.h l false i (point_small l ck)
    (y := z) ((toZFSet_mem_S l).mpr l.pos)
  obtain ⟨r, ins, g, e, task', p, q, h, f⟩ := s.make d.1 small cb i valid empty
  have free : s.Free t D i (add r i) (keep r i) := by
    rw [p, h]
    apply s.beyond bound u tx
    intro v hv
    obtain rfl := ((ops s.h).singleton_spec v y).mp hv
    exact ⟨ty, miss⟩
  have other : s.Free t D (!i) (add r (!i)) (keep r (!i)) := by
    rw [q, f]
    have no (v : Obj β) (hv : Mem v N) : False := (ops s.h).empty_spec v hv
    exact ⟨fun v hv => (no v hv).elim,
      fun _ _ _ _ => ⟨fun v hv => (no v hv).elim, fun v hv => (no v hv).elim⟩⟩
  have purpose : s.Purpose (s.zone t) (s.history t) r := by
    refine ⟨a, av, ?_, ?_, i, .inl ?_⟩
    · dsimp only [a]
      rwa [ka, ua, wa]
    · dsimp only [a]
      rwa [ka, e]
    · unfold Auxiliary
      dsimp only [a]
      rw [ka, ua, p, h]
      exact ⟨task', ⟨x, ((ops s.h).singleton_spec _ _).2 rfl, hx⟩,
        y, ((ops s.h).singleton_spec _ _).2 rfl, hy⟩
  obtain ⟨v, a', m, lev', b'⟩ := s.capture d e ins g i free other purpose
  obtain ⟨⟨x', hx', hit⟩, y', hy', no⟩ := s.auxiliary_selected d n m lev' (b'.trans task')
  exact mono.elim (fun b => no (b _ hy')) (fun b => b _ hx' hit)

end OrdinalRecursion.Regular.Setting

end
