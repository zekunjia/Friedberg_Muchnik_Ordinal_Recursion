module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.AvoidEligibility

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order High Eval

universe u

variable {β μ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y r t s u e w H A B O Y N V z l : Γ → Obj β}

variable {R : ObjRel3 β} {f : Obj β → Obj β}

def Decision (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (s H B O Y : Obj β) :=
  (action Y = (ops h).empty ∧ ∀ i u, Mem u s → ∀ T, Mem T O →
    Excluded h μ R s H B O Y i u T) ∨
  ∃ i u T, action Y = encode h i u T ∧ Eligible h μ R s H B O Y i u T ∧
    ∀ j v, Mem v s → ∀ W, Mem W O →
      ¬ Earlier j v i u ∨ Excluded h μ R s H B O Y j v W

theorem both_native {p : Γ → Bool → Prop} (g : ∀ i, SigmaOne Mem v (fun w => p w i)) :
    SigmaOne Mem v (fun w => ∀ i, p w i) :=
  ((g false).conj (g true)).congr fun _ => by rw [Bool.forall_bool]

theorem either_native (h : IsSuccLimit β) {p : Γ → Bool → Prop}
    (g : ∀ i, SigmaOne Mem v (fun w => p w i)) :
    SigmaOne Mem v (fun w => ∃ i, p w i) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  exact ((g false).disj (g true)).congr fun _ => by rw [Bool.exists_bool]

theorem decision_native (h : IsSuccLimit β) (hc : Collection β) (le : μ ≤ projectum β)
    (g : Grouping.Stable h μ R f)
    (hs : Term v s) (c : Simple v H) (d : Simple v B) (o : Term v O) (p : Simple v Y) :
    SigmaOne Mem v (fun w => Decision h μ R (s w) (H w) (B w) (O w) (Y w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have u := (Term.last (v := v)).lift
  have T := Term.last (v := Bind v)
  have k (i) := excluded_native h hc le g hs.lift.lift.simple c.lift.lift d.lift.lift
    o.lift.lift.simple p.lift.lift i u.simple T.simple
  have q := (simple_action p).eq (Term.param (ops h).empty).simple
  unfold Decision
  refine (SigmaOne.conj (.matrix q) (both_native fun i =>
    bounded_forall h hc hs (bounded_forall h hc o.lift (k i)))).disj ?_
  apply either_native h
  intro i
  have a := (simple_action p.lift.lift).eq
    (simple_triple (Term.param (boolObj h i)).simple u.simple T.simple)
  have b := eligible_native h le g hs.lift.lift.simple c.lift.lift d.lift.lift
    o.lift.lift.simple p.lift.lift i u.simple T.simple
  have t := (Term.last (v := Bind (Bind v))).lift
  have m (j) := bounded_earlier j i t.simple u.lift.lift.simple
  have r (j) := excluded_native h hc le g hs.lift.lift.lift.lift.simple c.lift.lift.lift.lift
    d.lift.lift.lift.lift o.lift.lift.lift.lift.simple p.lift.lift.lift.lift
    j t.simple Term.last.simple
  have no (j) := bounded_forall h hc hs.lift.lift
    (bounded_forall h hc o.lift.lift.lift ((SigmaOne.matrix (m j).neg).disj (r j)))
  refine ((SigmaOne.matrix a).conj (b.conj ((no false).conj (no true)))).ex.ex.congr ?_
  intro w
  refine exists_congr fun u => exists_congr fun T =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Bool.forall_bool]

theorem decision_iff (h : IsSuccLimit β) (g : Grouping.Stable h μ R f)
    {s H B O Y : Obj β} (hs : Cut β s) :
    Decision h μ R s H B O Y ↔
    (action Y = (ops h).empty ∧ ∀ i u T, ¬ Eligible h μ R s H B O Y i u T) ∨
      ∃ i u T, action Y = encode h i u T ∧ Eligible h μ R s H B O Y i u T ∧
        ∀ j v W, Eligible h μ R s H B O Y j v W → ¬ Earlier j v i u := by
  apply or_congr
  · exact and_congr_right fun _ =>
      ⟨fun a i u T t => (excluded_iff h g hs).mp (a i u t.1 T t.2.2.1) t,
        fun a i u _ T _ => (excluded_iff h g hs).mpr (a i u T)⟩
  · refine exists_congr fun i => exists_congr fun u => exists_congr fun T =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro a j v W t
      exact (a j v t.1 W t.2.2.1).resolve_right fun p => (excluded_iff h g hs).mp p t
    · intro a j v _ W _
      exact or_iff_not_imp_left.mpr fun p =>
        (excluded_iff h g hs).mpr fun b => a j v W b (not_not.mp p)

variable {a b o : Obj β → Obj β} {X Z W : Obj β → Prop}

theorem step_native (h : IsSuccLimit β) (hc : Collection β) (le : μ ≤ projectum β)
    (g : Grouping.Stable h μ R f) (na : Approx X a) (nb : Approx Z b)
    (no : Approx W o) :
    Native3 Mem (fun s H Y => Cut β s ∧ Step h μ R a b o s H Y) := by
  have t := @Term.coord (Obj β) 3
  have s := (t 0).lift.lift.lift
  have H := (t 1).lift.lift.lift.simple
  have Y := (t 2).lift.lift.lift.simple
  have A := (Term.last (v := coords (α := Obj β) 3)).lift.lift
  have B := (Term.last (v := Bind (coords (α := Obj β) 3))).lift
  have p := (na.native.apply s A).conj ((nb.native.apply s B).conj (no.native.apply s .last))
  have d := (SigmaOne.matrix (bounded_batches h H A.simple Y)).conj
    (decision_native h hc le g s H B.simple .last Y)
  refine (p.conj d).ex.ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨A, B, O, ⟨⟨hs, ha⟩, ⟨_, hb⟩, ⟨_, ho⟩⟩, tB, q⟩
    change a (w 0) = A at ha
    change b (w 0) = B at hb
    change o (w 0) = O at ho
    subst A B O
    exact ⟨hs, tB, (decision_iff h g hs).mp q⟩
  · rintro ⟨hs, k, q⟩
    exact ⟨a (w 0), b (w 0), o (w 0), ⟨⟨hs, rfl⟩, ⟨hs, rfl⟩, hs, rfl⟩,
      k, (decision_iff h g hs).mpr q⟩

theorem eligible_change {h : IsSuccLimit β} {s H B O Y Y' : Obj β} {i : Bool} {u T : Obj β}
    (eq : batch i Y = batch i Y') :
    Eligible h μ R s H B O Y i u T ↔ Eligible h μ R s H B O Y' i u T := by
  unfold Eligible Pending
  rw [eq]

theorem least_block {p : Bool → Obj β → Obj β → Prop}
    (a : ∃ i u T, p i u T) :
    ∃ i u T, p i u T ∧ ∀ j v W, p j v W → ¬ Earlier j v i u := by
  have non : {u | ∃ i T, p i u T}.Nonempty := by
    obtain ⟨i, u, T, m⟩ := a
    exact ⟨u, i, T, m⟩
  obtain ⟨u, ⟨i, T, m⟩, n⟩ := (InvImage.wf (fun u : Obj β => u.val) ZFSet.mem_wf).has_min _ non
  by_cases t : ∃ W, p false u W
  · obtain ⟨W, e⟩ := t
    refine ⟨false, u, W, e, ?_⟩
    rintro j v V g (l | ⟨_, _, q⟩)
    · exact n _ ⟨j, V, g⟩ l
    · cases q
  · refine ⟨i, u, T, m, ?_⟩
    rintro j v V g (l | ⟨rfl, rfl, _⟩)
    · exact n _ ⟨j, V, g⟩ l
    · exact t ⟨V, g⟩

theorem step_exists (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (a b o : Obj β → Obj β) (s H : Obj β) : ∃ Y, Step h μ R a b o s H Y := by
  obtain ⟨L, P, d⟩ := batches_exist h (a s) H
  let E := Eligible h μ R s H (b s) (o s) (triple L P (ops h).empty)
  by_cases x : ∃ i u T, E i u T
  · obtain ⟨i, u, T, m, n⟩ := least_block x
    let q := encode h i u T
    have e (j) : batch j (triple L P (ops h).empty) = batch j (triple L P q) := by
      simp only [batch, triple, fst_pair, snd_pair]
    exact ⟨_, d q, .inr ⟨i, u, T, by simp only [action, triple, snd_pair, q],
      (eligible_change (e i)).mp m, fun j v W k => n j v W ((eligible_change (e j)).mpr k)⟩⟩
  · exact ⟨_, d (ops h).empty, .inl
      ⟨by simp only [action, triple, snd_pair], fun i u T m => x ⟨i, u, T, m⟩⟩⟩

theorem steps_exist (h : IsSuccLimit β) (hc : sigmaOneCof β = β) (le : μ ≤ projectum β)
    (g : Grouping.Stable h μ R f) (na : Approx X a) (nb : Approx Z b)
    (no : Approx W o) : ∃ F, HasSteps h μ R a b o F := by
  have n := step_native h ((collection_iff h).mpr hc) le g na nb no
  let E := fun x Y => Cut β (fst x) ∧ Step h μ R a b o (fst x) (snd x) Y
  have ne : Native2 Mem E := n.on_simple (simple_fst (Term.coord 0).simple)
    (simple_snd (Term.coord 0).simple) (Term.coord 1).simple
  obtain ⟨U, nu, sub, t⟩ := uniformization h E ne
  let F := fun (_ : Obj β) s H Y => U (pair s H) Y
  have total (s H : Obj β) (hs : Cut (sigmaOneCof β) s) : ∃! Y, U (pair s H) Y := by
    obtain ⟨Y, y⟩ := step_exists h μ R a b o s H
    apply t
    refine ⟨Y, ?_⟩
    unfold E
    rw [fst_pair, snd_pair]
    rw [hc] at hs
    exact ⟨hs, y⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact nu.on_simple (simple_pair (Term.coord 1).simple (Term.coord 2).simple)
      (Term.coord 3).simple
  · exact fun _ s H v _ _ g k => (total s H v.2.1).unique g k
  · exact fun _ s H v => (total s H v.2.1).exists
  · intro s H Y m
    have k := (sub (pair s H) Y m).2
    rwa [fst_pair, snd_pair] at k

end OrdinalRecursion.Splitting.Avoid
