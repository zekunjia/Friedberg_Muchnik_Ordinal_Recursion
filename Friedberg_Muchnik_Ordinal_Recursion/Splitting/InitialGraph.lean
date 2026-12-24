module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameSelection
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Graph

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Tame

open Eval High Decision

variable {E G : Obj β → Obj β → Prop} {i b x s : Obj β} (h : IsSuccLimit β)

def Appears (G : Obj β → Obj β → Prop) (i s : Obj β) :=
  ∃ L x, Fresh G s L ∧ RowAt L i x

theorem Stages.value {s L : Obj β} (g : Stages (Requests E) G) (f : Fresh G s L)
    (u : RowAt L i x) : E i x := by
  obtain ⟨j, y, eq, r⟩ := (g.cover _).mpr ⟨s, ((g.fresh_iff f).mp u).1⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
  exact r

include h in
theorem prefix_complete (pc : projectum β ≤ sigmaOneCof β)
    (g : Stages (Requests E) G) (one : ∀ i x y, E i x → E i y → x = y)
    (c : Cut (projectum β) b) :
    ∃ s J, G s J ∧ ∀ i x, Mem i b → E i x → RowAt J i x := by
  have n : Native2 Mem (Appears G) := by
    have i := (@Term.coord (Obj β) 2 0).lift.lift
    have s := (@Term.coord (Obj β) 2 1).lift.lift
    have L := (Term.last (v := coords (α := Obj β) 2)).lift
    exact (((g.fresh_native h).apply s L).conj
      (.matrix ((simple_pair i.simple Term.last.simple).mem L.simple))).ex.ex
  have u : ∀ i s t, Appears G i s → Appears G i t → s = t := by
    rintro i s t ⟨L, x, f, z⟩ ⟨M, y, a, k⟩
    obtain rfl := one _ _ _ (g.value f z) (g.value a k)
    exact g.unique_time f a z k
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) b).mp c
  obtain ⟨s, cs, e⟩ := bound_stages h d (d.trans_le pc) n u
  obtain ⟨J, v, _⟩ := g.total s cs
  refine ⟨s, J, v, fun i x m a => ?_⟩
  obtain ⟨t, L, f, z⟩ := g.first h (show Requests E (pair i x) from ⟨i, x, rfl, a⟩)
  obtain ⟨A, r, y⟩ := ((g.fresh_iff f).mp z).1
  exact g.increasing _ _ _ _ r v (e i t m (g.domain _ _ r) ⟨L, x, f, z⟩) y

def InitialGraph (E : Obj β → Obj β → Prop) (b J : Obj β) :=
  Cut (projectum β) b ∧ ∀ z, Mem z J ↔ ∃ i, Mem i b ∧ ∃ x, E i x ∧ z = pair i x

theorem InitialGraph.row {J : Obj β} (a : InitialGraph E b J) :
    RowAt J i x ↔ Mem i b ∧ E i x := by
  rw [RowAt, a.2]
  constructor
  · rintro ⟨j, m, y, e, f⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp f
    exact ⟨m, e⟩
  · exact fun ⟨m, e⟩ => ⟨i, m, x, e, rfl⟩

theorem initial_iff (g : Stages (Requests E) G) (a : Cut (projectum β) b)
    {J M : Obj β} (v : G s J) (e : M = cut b J) :
    InitialGraph E b M ↔ ¬ ∃ i x, Mem i b ∧ E i x ∧ ¬ RowAt M i x := by
  refine ⟨fun t ⟨_, _, m, f, no⟩ => no (t.row.mpr ⟨m, f⟩), fun t => ⟨a, fun z => ?_⟩⟩
  constructor
  · intro p
    obtain ⟨i, m, x, y, eq⟩ := mem_cut.mp (show Mem z (cut b J) from e ▸ p)
    obtain ⟨j, r, k, u⟩ := (g.cover (pair i x)).mpr ⟨s, J, v, y⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp k
    exact ⟨i, m, x, u, eq⟩
  · rintro ⟨i, m, x, y, rfl⟩
    exact not_not.mp fun no => t ⟨i, x, m, y, no⟩

include h in
theorem initial_graph (pc : projectum β ≤ sigmaOneCof β)
    (n : Native2 Mem E) (one : ∀ i x y, E i x → E i y → x = y) :
    StrictGraph Mem (InitialGraph E) ∧ ∀ b, Cut (projectum β) b → ∃! J, InitialGraph E b J := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨G, g⟩ := stages h n.pack_pairs
  have total (b) (c : Cut (projectum β) b) :
      ∃ s J, G s J ∧ InitialGraph E b (cut b J) := by
    obtain ⟨s, J, v, f⟩ := prefix_complete h pc g one c
    exact ⟨s, J, v, (initial_iff g c v rfl).mpr fun ⟨i, x, m, e, no⟩ =>
      no (cut_row.mpr ⟨m, f i x m e⟩)⟩
  have uniq (b M J) (a : InitialGraph E b M) (f : InitialGraph E b J) : M = J :=
    obj_ext fun z => (a.2 z).trans (f.2 z).symm
  refine ⟨?_, fun b c => ?_⟩
  · have i := (Term.last (v := coords (α := Obj β) 2)).lift
    have b := (@Term.coord (Obj β) 2 0).lift.lift
    have y := (@Term.coord (Obj β) 2 1).lift.lift
    have a := (SigmaOne.matrix (Bounded.mem i b)).conj ((n.apply i .last).conj
      (.matrix (((simple_pair i.simple Term.last.simple).mem y.simple).neg)))
    have k := (g.native.apply i .last).conj
      (.matrix (y.simple.eq (simple_cut b.simple Term.last.simple)))
    have d := SigmaOne.matrix (Bounded.cut h (projectum_le h) (Term.coord (0 : Fin 2)))
    apply ((d.conj k.ex.ex).strict.conj (SigmaTwo.rejection a.ex.ex)).congr
    intro t
    constructor
    · rintro ⟨⟨c, s, J, v, e⟩, r⟩
      exact (initial_iff g c v e).mpr r
    · intro r
      obtain ⟨s, J, v, f⟩ := total _ r.1
      have e := uniq _ _ _ r f
      exact ⟨⟨r.1, s, J, v, e⟩, (initial_iff g r.1 v e).mp r⟩
  · obtain ⟨s, J, v, f⟩ := total _ c
    exact ⟨_, f, fun _ a => uniq _ _ _ a f⟩

end Tame
end OrdinalRecursion.Splitting
