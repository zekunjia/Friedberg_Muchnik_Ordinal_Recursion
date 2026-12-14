module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Diagonal

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}}

namespace Regular.Setting

variable {s : Setting β} {i : Bool} {e : Obj β}

theorem Correct.impossible (c : s.Correct i e) : False := by
  obtain ⟨k, n⟩ := s.list.onto e
  have ck := s.list.domain _ _ n
  obtain ⟨D, d, kd, z, pred, trace⟩ := s.predict (s.output_native (!i)) ck
  obtain ⟨T, ct, dt, bound⟩ := s.extent_bound d.1
  obtain ⟨x, cx, tx⟩ := s.calm_above ct
  obtain ⟨U, V, w, test, q⟩ := (c x).mp (cx.missing i)
  obtain ⟨u, Y, cy, ready⟩ := support d trace q
  obtain ⟨b, cb, xb, yb⟩ := above s.h cx.1 cy
  obtain ⟨f, h⟩ := (s.named _ _).mp n
  let a := ticket k e f z x U V w
  obtain ⟨ka, ea, fa, za, xa, ua, va, wa⟩ := ticket_fields k e f z x U V w
  obtain ⟨v, visible⟩ := s.covers a
  let t := max u v
  have av : Mem a (s.zone t) := visible t (le_max_right _ _)
  obtain ⟨B, F, fit, free, pos', neg'⟩ := ready t (le_max_left _ _)
  have fit' : Fits D b B F := by
    constructor
    · intro y hy
      obtain ⟨p, m, n'⟩ := fit.1 y hy
      exact ⟨p, cut_trans cb m yb, n'⟩
    · intro y hy
      obtain ⟨p, m⟩ := fit.2 y hy
      exact ⟨p, cut_trans cb m yb⟩
  let A := (ops s.h).singleton x
  let C := (ops s.h).empty
  have first : Fits D b A C := by
    refine ⟨?_, fun y hy => ((ops s.h).empty_spec _ hy).elim⟩
    intro y hy
    obtain rfl := ((ops s.h).singleton_spec y x).mp hy
    exact ⟨cut_trans cx.1 dt tx, xb, (ops s.h).empty_spec _⟩
  have zm : z.val ∈ S (projectum β) := by
    obtain ⟨δ, lt, eq⟩ := mem_toZFSet_iff.mp d.1
    obtain ⟨τ, ht, _, small⟩ := s.predicts.small δ lt
    exact S_mono ht.le (small D z eq.symm pred)
  have small := key_small s.h (projectum_limit s.h) true i
    (point_small (projectum_limit s.h) ck) zm
  obtain ⟨r, ins, g, lev', task', p, p', m, m'⟩ := s.make d.1 small cb i first fit'
  have one : s.Free t D i (add r i) (keep r i) := by
    rw [p, m]
    exact s.beyond bound ct tx i (fun y hy => ((ops s.h).empty_spec y hy).elim)
  have other : s.Free t D (!i) (add r (!i)) (keep r (!i)) := by
    rwa [p', m']
  have purpose : s.Purpose (s.zone t) (s.history t) r := by
    refine ⟨a, av, ?_, ?_, i, .inr ?_⟩
    · dsimp only [a]
      rwa [ka, ea, fa]
    · dsimp only [a]
      rwa [ka, lev']
    · unfold Diagonal
      dsimp only [a]
      rw [ka, ea, za, xa, ua, va, wa, p, p', m', lev']
      exact ⟨task', pred, test, ((ops s.h).singleton_spec x x).mpr rfl, pos', neg'⟩
  obtain ⟨j, r', chosen, eq, key'⟩ := s.capture d lev' ins g i one other purpose
  exact c.forbidden d n trace chosen eq (key'.trans task')

theorem no_test (s : Setting β) (i : Bool) :
    ¬ Test Mem (fun x => ¬ s.Output i x) (s.Output (!i)) := by
  rintro ⟨E, n, g⟩
  obtain ⟨e, he⟩ := s.universal E n
  have c : s.Correct i e := by
    intro x
    refine (g x).trans ?_
    constructor
    · rintro ⟨U, V, a, b⟩
      obtain ⟨w, hw⟩ := (he x U V).1 a
      exact ⟨U, V, w, hw, b⟩
    · rintro ⟨U, V, w, a, b⟩
      exact ⟨U, V, (he x U V).2 ⟨w, a⟩, b⟩
  exact c.impossible

end Regular.Setting

theorem no_negative_tests_regular (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) := by
  obtain ⟨s⟩ := Regular.setting_exists h hc hd
  exact ⟨s.Output, s.output_native, s.no_test⟩

theorem incomparable_regular (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) : IncomparableAt β := by
  obtain ⟨A, a, g⟩ := no_negative_tests_regular h hc hd
  exact ⟨A, a, fun i E => g i (E.weak (ops h)).2⟩

end OrdinalRecursion

end
