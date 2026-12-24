module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.InitialGraph
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Families

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Reservations

open Eval High Tame Pairing

variable (h : IsSuccLimit β) {E D : Obj β → Obj β → Prop}
  {Q : ObjRel3 β} {V : Obj β → Obj β} {b i x y s t : Obj β}

def Listed (E : Obj β → Obj β → Prop) (R : ObjRel3 β) (i P : Obj β) :=
  Cut (projectum β) i ∧ ∃ b k w, Decode i b k ∧ E k (pair P w) ∧ R b P w

include h in
theorem listed_native (e : Native2 Mem E) (r : Native3 Mem Q) :
    Native2 Mem (Listed E Q) := by
  let v := coords (α := Obj β) 2
  have i := (@Term.coord (Obj β) 2 0)
  have p := (@Term.coord (Obj β) 2 1).lift.lift.lift
  have b := (Term.last (v := v)).lift.lift
  have k := (Term.last (v := Bind v)).lift
  have w := Term.last (v := Bind (Bind v))
  have u := (native_decode h).apply i.lift.lift.lift b k
  have a := e.on_simple k.simple (simple_pair p.simple w.simple)
  exact (SigmaOne.matrix (Bounded.cut h (projectum_le h) i)).conj
    ((u.conj (a.conj (r.apply b p w))).ex.ex.ex)

theorem decoding {j u v : Obj β} (a : Decode i b j) (c : Decode i u v) : b = u ∧ j = v := by
  obtain ⟨r, _, e, f, g⟩ := a
  obtain ⟨s, _, e', f', g'⟩ := c
  obtain rfl := toZFSet_injective (e.trans e'.symm)
  exact ⟨Subtype.ext (f.symm.trans f'), Subtype.ext (g.symm.trans g')⟩

theorem single (e : ListsLevel (projectum β) E) (i x y : Obj β)
    (a : Listed E Q i x) (b : Listed E Q i y) : x = y := by
  obtain ⟨_, _, _, _, q, u, _⟩ := a
  obtain ⟨_, _, _, _, r, v, _⟩ := b
  obtain ⟨rfl, rfl⟩ := decoding q r
  exact (pair_eq.mp (e.single _ _ _ u v)).1

def Keep (E : Obj β → Obj β → Prop) (Q : ObjRel3 β) (i P : Obj β) :=
  Listed E (fun _ _ _ => True) i P ∧ ¬ Listed E Q i P

theorem keep_sound (r : ∀ b P, (Cut (projectum β) b ∧ V b = P) ↔ ∃ w, ¬ Q b P w)
    (a : Keep E Q i x) (m : Mem i b) (c : Cut (projectum β) b) :
    ∃ j, Mem j b ∧ V j = x := by
  obtain ⟨⟨d, j, k, w, y, z, _⟩, no⟩ := a
  have eq := (r j x).mpr ⟨w, fun n => no ⟨d, j, k, w, y, z, n⟩⟩
  refine ⟨j, ?_, eq.2⟩
  obtain ⟨u, _, a, f, _⟩ := y
  obtain ⟨v, _, g⟩ := mem_toZFSet_iff.mp c
  unfold Mem at *
  rw [← a, ← g] at m
  rw [← f, ← g]
  exact toZFSet_mem_toZFSet_iff.mpr
    (((left_le (unpair u).1 (unpair u).2).trans (code_unpair u).le).trans_lt
      (toZFSet_mem_toZFSet_iff.mp m))

include h in
theorem keep_complete (e : ListsLevel (projectum β) E)
    (r : ∀ b P, (Cut (projectum β) b ∧ V b = P) ↔ ∃ w, ¬ Q b P w)
    (a : Cut (projectum β) b) : ∃ i, Keep E Q i (V b) := by
  obtain ⟨w, n⟩ := (r _ _).mp ⟨a, rfl⟩
  obtain ⟨k, f⟩ := e.onto (pair (V b) w)
  obtain ⟨u, m, rfl⟩ := (cut_iff h (projectum_le h) b).mp a
  obtain ⟨v, l, rfl⟩ := (cut_iff h (projectum_le h) k).mp (e.domain _ _ f)
  have c := code_lt_projectum h m l
  have d := (decode_point h (c.trans_le (projectum_le h)) (m.trans_le (projectum_le h))
    (l.trans_le (projectum_le h))).mpr rfl
  refine ⟨_, ⟨(cut_point h _).mpr c, _, _, w, d, f, trivial⟩, ?_⟩
  rintro ⟨_, _, _, z, p, t, q⟩
  obtain ⟨rfl, rfl⟩ := decoding d p
  obtain rfl := (pair_eq.mp (e.single _ _ _ f t)).2
  exact n q

def Eventually (P : Obj β → Prop) :=
  ∃ s, Cut (sigmaOneCof β) s ∧ ∀ t, Cut (sigmaOneCof β) t → Mem s t → P t

theorem Eventually.mono {P R : Obj β → Prop} (a : Eventually P)
    (m : ∀ t, Cut (sigmaOneCof β) t → P t → R t) : Eventually R :=
  let ⟨s, c, u⟩ := a
  ⟨s, c, fun t d e => m t d (u t d e)⟩

theorem Eventually.and {P R : Obj β → Prop} (a : Eventually P)
    (b : Eventually R) : Eventually (fun t => P t ∧ R t) := by
  obtain ⟨s, c, f⟩ := a
  obtain ⟨r, d, g⟩ := b
  rcases compare c d with m | rfl | m
  · exact ⟨r, d, fun t h l => ⟨f t h
      (((ZFSet.isOrdinal_toZFSet _).mem h).isTransitive.mem_trans m l), g t h l⟩⟩
  · exact ⟨s, c, fun t h l => ⟨f t h l, g t h l⟩⟩
  · exact ⟨s, c, fun t h l => ⟨f t h l, g t h
      (((ZFSet.isOrdinal_toZFSet _).mem h).isTransitive.mem_trans m l)⟩⟩

include h in
theorem extend {δ : Ordinal.{u}} (l : IsSuccLimit δ) (d : δ ≤ β) (c : Cut δ b) :
    ∃ z, Cut δ z ∧ Mem b z := by
  obtain ⟨u, a, rfl⟩ := (cut_iff h d b).mp c
  have e := l.succ_lt a
  exact ⟨point h (e.trans_le d), (cut_point h _).mpr e, (point_mem h _ _).mpr (lt_succ _)⟩

structure Display (V : Obj β → Obj β) (D : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem D
  total : TotalOn (sigmaOneCof β) D
  sound : ∀ b, Cut (projectum β) b → Eventually fun t =>
    ∀ J, D t J → ∀ i P, Mem i b → RowAt J i P → Included P (V b)
  covers : ∀ b, Cut (projectum β) b → ∃ i, Cut (projectum β) i ∧
    Eventually fun t => ∀ J, D t J → RowAt J i (V b)

include h in
theorem stable (pc : projectum β ≤ sigmaOneCof β) (g : Stages (Requests E) D)
    (one : ∀ i x y, E i x → E i y → x = y) (c : Cut (projectum β) b) :
    Eventually fun t => ∀ J, D t J → ∀ i P, Mem i b → (RowAt J i P ↔ E i P) := by
  obtain ⟨s, A, a, m⟩ := prefix_complete h pc g one c
  refine ⟨s, g.domain _ _ a, fun t _ l J f i P v => ⟨fun z => ?_,
    fun e => g.increasing _ _ _ _ a f l (m i P v e)⟩⟩
  obtain ⟨k, x, e, r⟩ := (g.cover (pair i P)).mpr ⟨t, J, f, z⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp e
  exact r

include h in
theorem display (pc : projectum β ≤ sigmaOneCof β) (v : IncreasingFamily V) :
    ∃ D, Display V D := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨E, ne, e⟩ := names h
  obtain ⟨Q, nq, r⟩ := v.graph.rejection h
  let T := fun (_ _ _ : Obj β) => True
  have n : Native3 Mem T := (SigmaOne.matrix (Bounded.eq (R := Mem)
    (Term.coord (0 : Fin 3)) (Term.coord 0))).congr fun _ => iff_true_intro rfl
  obtain ⟨F, f⟩ := stages h (listed_native h ne n).pack_pairs
  obtain ⟨G, g⟩ := stages h (listed_native h ne nq).pack_pairs
  let R := fun t J => ∃ A B, F t A ∧ G t B ∧ J = remove A B
  have correct (b) (c : Cut (projectum β) b) :
      Eventually fun t => ∀ J, R t J → ∀ i P, Mem i b → (RowAt J i P ↔ Keep E Q i P) := by
    apply ((stable h pc f (single e) c).and (stable h pc g (single e) c)).mono
    rintro t _ ⟨u, k⟩ _ ⟨A, B, a, z, rfl⟩ i P m
    exact mem_remove.trans (and_congr (u A a i P m) (not_congr (k B z i P m)))
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · have i := @Term.coord (Obj β) 2
    have a := (Term.last (v := coords (α := Obj β) 2)).lift
    have m := (i 1).lift.lift.simple.eq (simple_remove a.simple Term.last.simple)
    exact ((f.native.apply (i 0).lift.lift a).conj
      ((g.native.apply (i 0).lift.lift .last).conj (.matrix m))).ex.ex
  · intro t c
    obtain ⟨A, m, ma⟩ := f.total _ c
    obtain ⟨B, p, pb⟩ := g.total _ c
    refine ⟨_, ⟨A, B, m, p, rfl⟩, ?_⟩
    rintro _ ⟨Y, Z, a, b, rfl⟩
    rw [ma _ a, pb _ b]
  · intro b c
    apply (correct b c).mono
    intro t _ z J u i P k a
    obtain ⟨j, m, rfl⟩ := keep_sound r ((z J u i P k).mp a) k c
    exact v.increasing _ _ c m
  · intro b c
    obtain ⟨i, k⟩ := keep_complete h e r c
    obtain ⟨d, m, a⟩ := extend h (projectum_limit h) (projectum_le h) k.1.1
    exact ⟨i, k.1.1, (correct d m).mono fun t _ f J u => (f J u i _ a).mpr k⟩

end Reservations
end OrdinalRecursion.Splitting
