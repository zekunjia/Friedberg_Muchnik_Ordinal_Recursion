module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanDecoder
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMatrix

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {F Y : Obj height.{u} → Prop} {E : Obj height.{u} → Obj height → Prop}
  {D P U Q x : Obj height.{u}} {i j : Ordinal.{u}}

def Output (E : Obj height.{u} → Obj height → Prop) (U Q z : Obj height.{u}) :=
  ¬ E (Eval.pair U Q) z

def Reduces (E : Obj height.{u} → Obj height → Prop) (Y F : Obj height → Prop) :=
  ∀ U, Success Y U ↔ ∃ Q z, Cut alpha z ∧ Output E U Q z ∧ Success F Q

def Claim (E : Obj height.{u} → Obj height → Prop) (U Q : Obj height.{u}) :=
  ∃ z, Cut alpha z ∧ Output E U Q z

theorem strict_claim {S : Obj height.{u} → Obj height → Prop} (s : StrictGraph Mem S) :
    ∃ E, Native2 Mem E ∧ ∀ U Q, S U Q ↔ Claim E U Q := by
  obtain ⟨R, r, e⟩ := s.rejection limit
  obtain ⟨N, n⟩ := presentation limit.{u} cof_below.1.le
  let B := fun p z => ∃ U Q w, p = Eval.pair U Q ∧ N z w ∧ R U Q w
  have b : Native2 Mem B := by
    let q := coords (α := Obj height.{u}) 2
    have U := (Term.last (v := q)).lift.lift
    have Q := (Term.last (v := Bind q)).lift
    have eq := (Term.coord (0 : Fin 2)).lift.lift.lift.simple.eq (U.simple_pair Q)
    have v := n.native.apply (Term.coord (1 : Fin 2)).lift.lift.lift .last
    exact ((SigmaOne.matrix eq).conj (v.conj (r.apply U Q .last))).ex.ex.ex
  refine ⟨B, b, fun U Q => ?_⟩
  constructor
  · intro a
    obtain ⟨w, t⟩ := (e U Q).mp a
    obtain ⟨z, h⟩ := n.list.onto w
    refine ⟨z, projectum_eq ▸ n.list.domain _ _ h, ?_⟩
    rintro ⟨_, _, v, eq, d, m⟩
    obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp eq
    exact t (n.list.single _ _ _ d h ▸ m)
  · rintro ⟨z, c, t⟩
    rw [← projectum_eq] at c
    obtain ⟨w, h, _⟩ := n.total _ c
    exact (e U Q).mpr ⟨w, fun y => t ⟨U, Q, w, rfl, h, y⟩⟩

theorem reduces_of_offers (p : Offers (Success Y) (Success F)) :
    ∃ E, Native2 Mem E ∧ Reduces E Y F := by
  obtain ⟨S, s, spec⟩ := p
  obtain ⟨B, b, h⟩ := strict_claim s
  refine ⟨B, b, fun U => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨Q, a, g⟩
    obtain ⟨z, c, t⟩ := (h U Q).mp a
    exact ⟨Q, z, c, t, g⟩
  · rintro ⟨Q, z, c, t, g⟩
    exact ⟨Q, (h U Q).mpr ⟨z, c, t⟩, g⟩

theorem block_incl (m : Included U D) : Included (block U) (block D) := by
  intro z mz
  obtain ⟨a, t, rfl, v, w⟩ := productObj_iff.mp mz
  exact productObj_iff.mpr ⟨_, _, rfl, m a v, w⟩

theorem segment_incl (hi : i < omegaOne) (hj : j < omegaOne) (le : i ≤ j) :
    Included (segment hi) (segment hj) :=
  fun _ m => toZFSet_subset_toZFSet_iff.mpr (alephL_mono.monotone le) m

theorem segment_cut (hi : i < omegaOne) : Cut alpha (segment hi) :=
  (cut_point limit _).mpr (alephL_lt.mpr hi)

theorem Valid.bound (p : Valid P) : ∃ i, ∃ a : i < omegaOne, Included P (block (segment a)) := by
  obtain ⟨U, c, m⟩ := p
  obtain ⟨μ, lt, rfl⟩ := (cut_iff limit proper.le U).mp c
  obtain ⟨i, a, h⟩ := cofinal lt
  exact ⟨i, a, fun _ t => block_incl (U := point limit (lt.trans proper)) (D := segment a)
    (fun _ v => toZFSet_subset_toZFSet_iff.mpr h.le v) _ (m _ t)⟩

theorem cut_bound (c : Cut alpha x) : ∃ i, ∃ a : i < omegaOne, Mem x (segment a) := by
  obtain ⟨μ, lt, rfl⟩ := (cut_iff limit proper.le x).mp c
  obtain ⟨i, a, h⟩ := cofinal lt
  exact ⟨i, a, (point_mem limit _ _).mpr h⟩

noncomputable def idx (hi : i < omegaOne) : Obj height :=
  point limit (hi.trans (one_lt_alpha.trans proper))

theorem idx_graph (hi : i < omegaOne) : Graph omegaOne alephL (idx hi) (segment hi) :=
  ⟨i, hi, rfl, rfl⟩

def Use (E : Obj height.{u} → Obj height → Prop) (Y F : Obj height → Prop)
    (M N : Obj height.{u}) :=
  ∃ U L Q z, Exact (fun x => ¬ Y x) (block M) U ∧
    Exact (fun x => ¬ F x) (block N) L ∧ Included Q L ∧ Mem z N ∧ Output E U Q z

theorem use_mono (f : Matrix F) {M N N' : Obj height.{u}} (u : Use E Y F M N)
    (c : Cut alpha N') (sub : Included N N') : Use E Y F M N' := by
  obtain ⟨U, L, Q, z, t, e, q, m, r⟩ := u
  obtain ⟨L', d⟩ := f.maximum c
  refine ⟨U, L', Q, z, t, d, ?_, sub _ m, r⟩
  intro x mx
  obtain ⟨a,b⟩ := (e _).mp (q _ mx)
  exact (d x).mpr ⟨block_incl sub x a, b⟩

theorem use_exists (y : Matrix Y) (f : Matrix F) (r : Reduces E Y F)
    (hi : i < omegaOne) :
    ∃ j, ∃ hj : j < omegaOne, Use E Y F (segment hi) (segment hj) := by
  obtain ⟨U, u⟩ := y.maximum (segment_cut hi)
  obtain ⟨Q, z, c, p, q⟩ := (r _).mp (success_of_exact (segment_cut hi) u)
  obtain ⟨m, hm, b⟩ := q.1.bound
  obtain ⟨n, hn, a⟩ := cut_bound c
  have j := max_lt hm hn
  obtain ⟨L, l⟩ := f.maximum (segment_cut j)
  refine ⟨_, j, U, L, Q, z, u, l, ?_, segment_incl hn j (le_max_right _ _) _ a, p⟩
  exact fun x g => (l _).mpr ⟨block_incl (segment_incl hm j (le_max_left _ _)) _ (b _ g),
    q.2 _ g⟩

end
end OrdinalRecursion.Splitting.Friedman
