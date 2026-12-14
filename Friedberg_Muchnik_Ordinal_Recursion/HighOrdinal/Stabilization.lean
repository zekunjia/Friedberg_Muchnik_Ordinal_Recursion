module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Bound
public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Injury

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open Ordinal Order
open High (simple_field)

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {r d : Obj β} {n m b N : CofinalityIndex β}

theorem bound_graph (hp : Checked p) (b : CofinalityIndex β) (f : Ordinal.{u} → Ordinal.{u})
    (h : ∀ i < b, ∃ N, Least hp i N ∧ f i.val = N.val) :
    StrictGraph (@Mem β) (Graph b.val f) := by
  let _ : Nonempty (Obj β) := ⟨zero⟩
  have cut := Bounded.cut limit (b.property.le.trans (sigmaOneCof_le limit))
    (@Term.coord (Obj β) 2 0)
  refine ((SigmaOne.strict (.matrix cut)).conj (bound_strict hp)).congr ?_
  intro w
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨i, hi, h0⟩ := mem_number (n := b) a
    obtain ⟨M, h1⟩ := cut_number e.2.choose_spec.1.1.1
    rw [h0, h1] at e
    obtain ⟨N, hn, fe⟩ := h i hi
    have eq := least_unique ((bound_iff hp _ _).1 e) hn
    exact ⟨i.val, hi, congrArg Subtype.val h0.symm,
      by rw [fe, ← eq, h1]; rfl⟩
  · rintro ⟨j, hj, eq, out⟩
    let i : CofinalityIndex β := ⟨j, hj.trans b.property⟩
    have h0 : w 0 = number i := Subtype.ext eq.symm
    obtain ⟨N, hn, fe⟩ := h i hj
    change (f i.val).toZFSet = (w 1).val at out
    rw [fe] at out
    have h1 : w 1 = number N := Subtype.ext out.symm
    rw [h0, h1]
    exact ⟨number_mem.2 (show i < b from hj), (bound_iff hp _ _).2 hn⟩

theorem lower_stable (hp : Checked p) (b : CofinalityIndex β) (hb : b.val < kappa β)
    (ih : ∀ i < b, ∃ N, Quiet hp i N) :
    ∃ N, ∀ n ≥ N, ∀ r, Fires hp n r → b ≤ place r := by
  have least : ∀ i < b, ∃ N, Least hp i N := by
    intro i hi
    obtain ⟨N, hN, m⟩ := wellFounded_lt.has_min {N | Quiet hp i N} (ih i hi)
    exact ⟨N, hN, fun j hj h => m j h hj⟩
  let f := fun j : Ordinal.{u} => if h : j < b.val then
    (least ⟨j, h.trans b.property⟩ h).choose.val else 0
  have h (i) (hi : i < b) : ∃ N, Least hp i N ∧ f i.val = N.val := by
    refine ⟨_, (least i hi).choose_spec, ?_⟩
    exact dite_eq_left (show i.val < b.val from hi)
  have z : StrictMap β b.val (sigmaOneCof β) f := by
    refine ⟨b.property.le.trans (sigmaOneCof_le limit), sigmaOneCof_le limit,
      ?_, bound_graph hp b f h⟩
    intro j hj
    let i : CofinalityIndex β := ⟨j, hj.trans b.property⟩
    obtain ⟨N, _, fe⟩ := h i hj
    change f i.val < _
    rw [fe]
    exact N.property
  obtain ⟨j, hj, g⟩ := z.bounded_sigmaOneCof limit Balanced.large hb
  refine ⟨⟨j, hj⟩, fun n hn r a => le_of_not_gt fun lt => ?_⟩
  obtain ⟨N, t, fe⟩ := h (place r) lt
  have l := g (place r).val lt
  rw [fe] at l
  exact (lt_irrefl _) (t.1 n ((show N < (⟨j, hj⟩ : CofinalityIndex β) from l).le.trans hn) r a)

theorem width_bound (hp : Checked p) (b : CofinalityIndex β) :
    ∃ δ < projectum β, ∃ N, ∀ n ≥ N, ∀ d, Fires hp n d → place d = b → Cut δ (address d) := by
  by_cases acts : ∃ m r, Fires hp m r ∧ place r = b
  · obtain ⟨m, r, f, rfl⟩ := acts
    have t := f.valid.2.2.2.1
    obtain ⟨j, hj, ej⟩ := (cut_iff limit (block_le.trans (sigmaOneCof_le limit)) (block r)).1 t
    let i : CofinalityIndex β := ⟨j, hj.trans_le block_le⟩
    have s : block r = number i := ej
    obtain ⟨N, stable⟩ := eligible_iff i hj
    refine ⟨succ (width β i.val), (projectum_limit limit).succ_lt (width_spec.1.maps _ hj),
      N, fun n hn d g he => ?_⟩
    have eq := g.valid.equal_place f.valid he
    have keyeq := (g.valid.fixed f.valid eq).2.trans s
    have e := g.valid.2.2.2
    rw [keyeq] at e
    have ne := (stable n hn _).1 e
    obtain ⟨a, ha, ea⟩ := (cut_iff limit (projectum_le limit) _).1
      (program_spec.2.domain _ _ g.valid.named)
    have le : a ≤ width β i.val := by
      apply le_of_not_gt
      intro bad
      rw [ea] at ne
      exact ne (toZFSet_mem_toZFSet_iff.2 bad)
    rw [ea]
    exact (cut_point limit _).2 (lt_succ_of_le le)
  · exact ⟨0, (projectum_limit limit).pos, first, fun n _ d g he => (acts ⟨n, d, g, he⟩).elim⟩

def AtTime (p : Predicate β) (b N : CofinalityIndex β) (a t : Obj β) : Prop :=
  ¬ Mem t (number N) ∧ ∃ F, Action p t F ∧
    ∃ d, Mem d F ∧ High.field 0 d = number b ∧ address d = a

theorem time_native (hp : Checked p) (b N : CofinalityIndex β) : Native2 Mem (AtTime p b N) := by
  have t := @Term.coord (Obj β) 2
  have lower := (Bounded.mem (R := Mem) (t 1) (.param (number N))).neg
  have a := (action_native hp).apply (t 1).lift .last
  have F := Term.last (v := coords (α := Obj β) 2)
  have k := (simple_field 0 Term.last.simple).eq (Term.param (v := Bind (Bind (coords 2)))
    (number b)).simple
  have v := (simple_field 8 Term.last.simple).eq (t 0).lift.lift.simple
  exact (SigmaOne.matrix lower).conj (a.conj (.matrix (F.simple.bex (k.conj v)))).ex

theorem time_iff (hp : Checked p) (b N : CofinalityIndex β) (a t : Obj β) :
    AtTime p b N a t ↔
      ∃ n ≥ N, t = number n ∧ ∃ d, Fires hp n d ∧ place d = b ∧ address d = a := by
  constructor
  · rintro ⟨le, F, f, d, m, k, e⟩
    obtain ⟨n, rfl, rfl⟩ := (action_iff hp).1 f
    exact ⟨n, le_of_not_gt (mt number_mem.2 le), rfl, d, m, by rw [place, k, index_number], e⟩
  · rintro ⟨n, le, rfl, d, f, k, e⟩
    exact ⟨mt number_mem.1 le.not_gt, _, (action_iff hp).2 ⟨n, rfl, rfl⟩, d, f,
      f.valid.key_eq.trans (congrArg number k), e⟩

theorem time_single (q : ∀ n ≥ N, ∀ r, Fires hp n r → b ≤ place r) {a t u : Obj β}
    (fa : AtTime p b N a t) (ga : AtTime p b N a u) : t = u := by
  obtain ⟨n, hn, rfl, r, f, rfl, rfl⟩ := (time_iff hp b N _ _).1 fa
  obtain ⟨m, hm, rfl, d, g, eq, er⟩ := (time_iff hp _ N _ _).1 ga
  apply number_eq.2
  rcases lt_trichotomy n m with lt | e | lt
  · exact (f.no_repeat (fun s hs => q s (hn.trans hs)) g lt eq.symm er.symm).elim
  · exact e
  · exact (g.no_repeat (fun s hs x v => eq.le.trans (q s (hm.trans hs) x v)) f lt eq er).elim

theorem stabilization (hp : Checked p) (b : CofinalityIndex β) (hb : b.val < kappa β) :
    ∃ N, Quiet hp b N := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    obtain ⟨N, q⟩ := lower_stable hp b hb (fun i hi => ih i hi (lt_trans hi hb))
    obtain ⟨δ, hd, M, w⟩ := width_bound hp b
    obtain ⟨j, hj, u⟩ := high_partial_bound limit Balanced.large hd (time_native hp b N)
      (fun _ _ _ _ _ _ => time_single q)
    let K : CofinalityIndex β := ⟨j, hj⟩
    refine ⟨max N (max M K), fun n hn d f => ?_⟩
    obtain ⟨hN, hM, hK⟩ := (show N ≤ n ∧ M ≤ n ∧ K ≤ n by simpa only [max_le_iff] using hn)
    refine lt_of_le_of_ne (q n hN d f) ?_
    intro e
    have t := (time_iff hp b N (address d) (number n)).2 ⟨n, hN, rfl, d, f, e.symm, rfl⟩
    exact hK.not_gt (number_mem.1 (u _ _ (w n hM d f e.symm) (number_cut n) t))

end OrdinalRecursion.HighOrdinal

end
