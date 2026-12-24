module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionClub

namespace OrdinalRecursion.Splitting.Prediction

@[expose] public section

open Order Ordinal ZFSet Pairing OrderCode Decision

universe u

open Marked (Qualifies qualifies_bounded First Any Step four_bounded fields_at first_exists step_single step_cut)

variable {β ρ δ : Ordinal.{u}} {x G i a X D z : Obj β} {Γ : Type (u + 1)}
  {v : Scope Γ (Obj β)}

noncomputable def carrier (h : IsSuccLimit β) (l : ScopeData β) : Obj β :=
  ⟨S (projectum β), by
    rw [← C_eq_S (projectum_limit h)]
    exact (C_mem_S h).mpr l.hp⟩

theorem fields (h : IsSuccLimit β) (l : ScopeData β) (hx : Cut (projectum β) x)
    (q : Qualifies (Eval.tag h 2) x G i a X D) :
    Mem i (carrier h l) ∧ Mem a (carrier h l) ∧ Mem X (carrier h l) ∧ Mem D (carrier h l) := by
  obtain ⟨ν, t, e⟩ := mem_toZFSet_iff.mp hx
  have cl : ClosedPairs (projectum β) := fun _ _ => code_lt_projectum h
  obtain ⟨δ, hδ, dl, lt⟩ := cl.above (l.omega h) t
  exact fields_at h (projectum_mCardinal h l.hp) le_rfl dl
    hδ (mem_toZFSet_iff.mpr ⟨ν, lt, e⟩) q

theorem step_total (h : IsSuccLimit β) (l : ScopeData β) (hx : Cut (projectum β) x) (G : Obj β) :
    ∃ z, Mem z (carrier h l) ∧ Step h x G z := by
  by_cases t : Any h x G
  · obtain ⟨i, a, X, D, f⟩ := first_exists h t
    obtain ⟨hi, ha, he, _⟩ := fields h l hx f.1
    exact ⟨Eval.triple i a X, pair_mem_S hi (pair_mem_S ha he), hx, .inl ⟨i, a, X, D, f, rfl⟩⟩
  · exact ⟨(ops h).empty, empty_mem_S (projectum_limit h), hx, .inr ⟨t, rfl⟩⟩

theorem four_iff (h : IsSuccLimit β) (l : ScopeData β) (hx : Cut (projectum β) x)
    (q : Obj β → Obj β → Obj β → Obj β → Prop)
    (test : ∀ i a X D, q i a X D → Qualifies (Eval.tag h 2) x G i a X D) :
    Marked.Four (carrier h l) q ↔ ∃ i a X D, q i a X D := by
  constructor
  · rintro ⟨i, _, a, _, X, _, D, _, t⟩
    exact ⟨i, a, X, D, t⟩
  · rintro ⟨i, a, X, D, t⟩
    obtain ⟨u, v, w, m⟩ := fields h l hx (test _ _ _ _ t)
    exact ⟨i, u, a, v, X, w, D, m, t⟩

def Wins (h : IsSuccLimit β) (l : ScopeData β) (x G i a X D : Obj β) : Prop :=
  Qualifies (Eval.tag h 2) x G i a X D ∧
    ¬ Marked.Four (carrier h l) (fun j b Y E => Qualifies (Eval.tag h 2) x G j b Y E ∧
      ZFSet.pair (Eval.pairTriple i a X D).val (Eval.pairTriple j b Y E).val ∉ graph (projectum β))

theorem wins_iff (h : IsSuccLimit β) (l : ScopeData β) (hx : Cut (projectum β) x) :
    Wins h l x G i a X D ↔ First h x G i a X D := by
  unfold Wins First
  apply and_congr_right
  intro _
  rw [four_iff h l hx _ (G := G) (fun _ _ _ _ t => t.1)]
  constructor
  · intro no j b Y E q
    exact graph_mono (projectum_le h) (not_not.mp fun bad => no ⟨j, b, Y, E, q, bad⟩)
  · rintro best ⟨j, b, Y, E, q, no⟩
    obtain ⟨hi, ha, he, hd⟩ := fields h l hx q
    apply no
    apply (graph_initial (projectum_le h)).previous _ (best _ _ _ _ q)
    exact (mem_domain_iff (projectum_limit h)).mpr
      (pair_mem_S (pair_mem_S hi (pair_mem_S ha he)) hd)

theorem wins_bounded (h : IsSuccLimit β) (l : ScopeData β)
    {x G i a X D : Γ → Obj β} (hx : Term v x) (hg : Term v G)
    (hi : Term v i) (ha : Term v a) (ht : Term v X) (hd : Term v D) :
    Bounded Mem v (fun w => Wins h l (x w) (G w) (i w) (a w) (X w) (D w)) := by
  let A : Obj β := ⟨graph (projectum β), graph_mem_S h l.hp⟩
  have f := qualifies_bounded h (.param (Eval.tag h 2)) hx hg hi ha ht hd
  have t := Eval.simple_pair (Eval.simple_triple_of_terms hi ha ht) hd.simple
  have j := (Term.last (v := v)).lift.lift.lift
  have b := (Term.last (v := Bind v)).lift.lift
  have Y := (Term.last (v := Bind (Bind v))).lift
  have u := Eval.simple_pair (Eval.simple_triple_of_terms j b Y) Term.last.simple
  have m := (Eval.simple_pair t.lift.lift.lift.lift u).mem (Term.param A).simple
  have e := qualifies_bounded h (.param (Eval.tag h 2)) hx.lift.lift.lift.lift
    hg.lift.lift.lift.lift j b Y .last
  exact f.conj (four_bounded (carrier h l)
    (q := fun w j b Y E => Qualifies (Eval.tag h 2) (x w) (G w) j b Y E ∧
      ZFSet.pair (Eval.pairTriple (i w) (a w) (X w) (D w)).val
        (Eval.pairTriple j b Y E).val ∉ graph (projectum β))
    (e.conj m.neg)).neg

variable {α : Ordinal.{u}} {h : IsSuccLimit β} {l : ScopeData β} {F : Obj β}

theorem local_rule (h : IsSuccLimit β) (l : ScopeData β) : LocalRule (Step h) := by
  let M := carrier h l
  have x := @Term.coord (Obj β) 3 0
  have g := @Term.coord (Obj β) 3 1
  have z := @Term.coord (Obj β) 3 2
  let v := coords (α := Obj β) 3
  have i := (Term.last (v := v)).lift.lift.lift
  have a := (Term.last (v := Bind v)).lift.lift
  have X := (Term.last (v := Bind (Bind v))).lift
  have q := qualifies_bounded h (.param (Eval.tag h 2)) x.lift.lift.lift.lift
    g.lift.lift.lift.lift i a X .last
  have w := wins_bounded h l x.lift.lift.lift.lift g.lift.lift.lift.lift i a X .last
  have e := z.lift.lift.lift.lift.simple.eq (Eval.simple_triple_of_terms i a X)
  have yes := four_bounded M (v := v)
    (q := fun u i a X D => Wins h l (u 0) (u 1) i a X D ∧ u 2 = Eval.triple i a X) (w.conj e)
  have no := four_bounded M (v := v)
    (q := fun u i a X D => Qualifies (Eval.tag h 2) (u 0) (u 1) i a X D) q
  have cut := Bounded.cut h (projectum_le h) x
  apply (cut.conj (yes.disj (no.neg.conj (.eq z (.param (ops h).empty))))).congr
  intro u
  apply and_congr_right
  intro hx
  have a₁ := four_iff h l hx (G := u 1)
    (fun i a X D => Wins h l (u 0) (u 1) i a X D ∧ u 2 = Eval.triple i a X)
    (fun _ _ _ _ t => t.1.1)
  have a₂ := four_iff h l hx (G := u 1)
    (fun i a X D => Qualifies (Eval.tag h 2) (u 0) (u 1) i a X D) (fun _ _ _ _ => id)
  exact or_congr (a₁.trans (by simp only [wins_iff h l hx]))
    (and_congr (not_congr a₂) Iff.rfl)

def Run (h : IsSuccLimit β) (l : ScopeData β) (D F : Obj β) : Prop :=
  Solves (Step h) D (carrier h l) F

theorem run_in_carrier (h : IsSuccLimit β) (l : ScopeData β) (ha : α < theta β)
    (r : Run h l (point h (ha.trans (l.bound h))) F) : Mem F (carrier h l) := by
  obtain ⟨ρ, hp, lt', om, rc⟩ := l.above h ha
  have cl : ClosedPairs ρ := fun _ _ => code_lt_cardinal h rc om.le
  obtain ⟨δ, dr, dl, lt⟩ := cl.above om lt'
  have rl := rc.isSuccLimit h om.le
  apply reflect_subset_of_le_projectum h (uniformization h)
    (projectum_mCardinal h l.hp) le_rfl rl hp F.property
  intro z hz
  let t := objOfMem (y := F) hz
  obtain ⟨x, hx, y, hy, e⟩ := r.1 t hz
  have ex : z = ZFSet.pair x.val y.val := congrArg Subtype.val e
  have row : RowAt F x y := by rw [RowAt, ← e]; exact hz
  have cx : Cut δ x := toZFSet_subset_toZFSet_iff.mpr lt.le hx
  rw [ex]
  apply pair_mem_S
  · obtain ⟨i, hi, ei⟩ := mem_toZFSet_iff.mp cx
    rw [← ei]
    exact (toZFSet_mem_S rl).mpr (hi.trans dr)
  · rcases ((r.2 x hx y hy).mp row).2 with ⟨i, a, X, D, q, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨hi, ha, ht, _⟩ := fields_at h rc hp.le dl dr cx q.1
      exact pair_mem_S hi (pair_mem_S ha ht)
    · exact empty_mem_S rl

theorem run_union (h : IsSuccLimit β) (l : ScopeData β) (ha : α ≤ theta β) :
    ∃ G : Obj β, ∀ z, Mem z G ↔ ∃ i, ∃ hi : i < α, ∃ F,
      Run h l (point h (hi.trans (ha.trans_lt (l.bound h)))) F ∧ Mem z F := by
  have hb := ha.trans_lt (l.bound h)
  let T := carrier h l
  let p := fun z : Obj β => ∃ x, Mem x (point h hb) ∧
    ∃ F, Mem F T ∧ Run h l x F ∧ Mem z F
  have b : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    exact (Term.param (point h hb)).simple.bex ((Term.param T).simple.bex
      (((local_rule h l).bounded_solves x.lift (.param T) .last).conj (.mem z.lift.lift .last)))
  obtain ⟨G, he⟩ := b.separate (p := p) T
  refine ⟨G, fun z => ?_⟩
  rw [he]
  constructor
  · rintro ⟨_, x, hx, F, _, v, hz⟩
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hb.le x).mp hx
    exact ⟨i, hi, F, v, hz⟩
  · rintro ⟨i, hi, F, v, hz⟩
    have ht := run_in_carrier h l (hi.trans_le ha) v
    exact ⟨(S_transitive _).mem_trans hz ht, point h (hi.trans hb), (point_mem h _ _).mpr hi,
      F, ht, v, hz⟩

theorem run_exists (h : IsSuccLimit β) (l : ScopeData β) (ha : α ≤ theta β) :
    ∃ F, Run h l (point h (ha.trans_lt (l.bound h))) F := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨(ops h).empty, fun z hz => ((ops h).empty_spec z hz).elim, ?_⟩
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_toZFSet_iff.mp (show Cut 0 x from hx)
    exact (hi.not_ge zero_le).elim
  | add_one α ih =>
    obtain ⟨G, r⟩ := ih ((lt_succ α).le.trans ha)
    exact (local_rule h l).extend h (ha.trans_lt (l.bound h)) r
  | limit α hl ih =>
    have hb := ha.trans_lt (l.bound h)
    obtain ⟨G, he⟩ := run_union h l ha
    have agrees {i} {F : Obj β} (hi : i < α) (v : Run h l (point h (hi.trans hb)) F)
        (x : Obj β) (hx : Mem x (point h (hi.trans hb))) (y : Obj β) :
        RowAt G x y ↔ RowAt F x y := by
      constructor
      · intro e
        obtain ⟨j, hj, U, w, eg⟩ := (he _).mp e
        have hx' := (w.1.row eg).1
        obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans hb).le x).mp hx
        exact (Solves.agree h _ _ w v ((point_mem h _ _).mp hx') hk y).mp eg
      · exact fun e => (he _).mpr ⟨i, hi, F, v, e⟩
    refine ⟨G, ?_, ?_⟩
    · intro z hz
      obtain ⟨j, hj, F, v, et⟩ := (he _).mp hz
      obtain ⟨x, hx, y, hy, e⟩ := v.1 z et
      exact ⟨x, toZFSet_subset_toZFSet_iff.mpr hj.le hx, y, hy, e⟩
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := (cut_iff h hb.le x).mp hx
      have hs := hl.succ_lt hi
      obtain ⟨F, v⟩ := ih _ hs (hs.le.trans ha)
      have hc : cut (point h (hi.trans hb)) G = cut (point h (hi.trans hb)) F := by
        apply cut_eq
        intro z hz
        exact agrees hs v z (toZFSet_subset_toZFSet_iff.mpr (lt_succ i).le hz)
      rw [hc, agrees hs v _ ((point_mem h _ _).mpr (lt_succ i))]
      exact v.2 _ ((point_mem h _ _).mpr (lt_succ i)) _ hy

def Table (h : IsSuccLimit β) (l : ScopeData β) (G : Obj β) : Prop :=
  Run h l (point h (l.bound h)) G

theorem table_exists (h : IsSuccLimit β) (l : ScopeData β) : ∃ G, Table h l G :=
  run_exists h l le_rfl

theorem Table.row (p : Table h l F) (hx : Cut (theta β) x) :
    RowAt F x z ↔ Mem z (carrier h l) ∧ Step h x F z := by
  rw [Solves.row p hx, step_cut]

theorem Table.total (p : Table h l F) (hx : Cut (theta β) x) :
    ∃! z, RowAt F x z := by
  obtain ⟨z, m, t⟩ := step_total h l (toZFSet_subset_toZFSet_iff.mpr (theta_le h (names h)) hx) F
  exact ⟨z, (p.row hx).mpr ⟨m, t⟩, fun _ q => step_single ((p.row hx).mp q).2 t⟩

theorem Table.hit (p : Table h l F) (hx : Cut (theta β) x)
    {i a X D : Obj β} (q : First h x F i a X D) : RowAt F x (Eval.triple i a X) := by
  obtain ⟨hi, ha, he, _⟩ := fields h l (toZFSet_subset_toZFSet_iff.mpr (theta_le h (names h)) hx) q.1
  exact (p.row hx).mpr ⟨pair_mem_S hi (pair_mem_S ha he),
    toZFSet_subset_toZFSet_iff.mpr (theta_le h (names h)) hx, .inl ⟨i, a, X, D, q, rfl⟩⟩

end
end OrdinalRecursion.Splitting.Prediction
