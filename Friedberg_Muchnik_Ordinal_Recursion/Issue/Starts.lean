module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Engine
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Spec

namespace OrdinalRecursion.Issue.Engine

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d y : Obj β}
  (D : Engine h l hk E U)

def Starts (z t d : Obj β) : Prop :=
  ∃ H V, Valid D.Next z t H ∧ Value D.Next z t V ∧ Fresh t H (seen V) d

theorem starts_native : Native3 Mem D.Starts := by
  have q := @Term.coord (Obj β) 3
  have H := Term.last (v := coords (α := Obj β) 3)
  have V := Term.last (v := Bind (coords (α := Obj β) 3))
  have Z := (q 0).lift.lift
  have T := (q 1).lift.lift
  exact ((D.history_native.apply Z T H.lift).conj
    ((D.value_native.apply Z T V).conj (.matrix
      (bounded_fresh T H.lift.simple (simple_fst V.simple) (q 2).lift.lift)))).ex.ex

theorem starts_info (e : D.Starts z t d) : Cut (sigmaOneCof β) t ∧ E d := by
  obtain ⟨_, _, g, v, m, _⟩ := e
  exact ⟨g.2.1, D.seen_event v m⟩

theorem starts_iff (g : Valid D.Next z t H) (v : Value D.Next z t V) :
    D.Starts z t d ↔ Fresh t H (seen V) d := by
  constructor
  · rintro ⟨H', V', g', v', f⟩
    rw [g.unique D.single g', v.unique D.single v']
    exact f
  · exact fun f => ⟨H, V, g, v, f⟩

theorem new_seen (a : D.Starts z t d) (v : Value D.Next z t V) : Mem d (seen V) := by
  obtain ⟨_, V', _, v', m, _⟩ := a
  rw [v.unique D.single v']
  exact m

theorem not_before (e : D.Starts z t d) (hs : Mem s t) (v : Value D.Next z s V) :
    ¬Mem d (seen V) := by
  obtain ⟨_, _, g, _, _, a⟩ := e
  exact D.read_at g hs v ▸ a s hs

include h in
theorem compare_time (hs : Cut (sigmaOneCof β) s) (ht : Cut (sigmaOneCof β) t) :
    Mem s t ∨ s = t ∨ Mem t s := by
  obtain ⟨a, _, rfl⟩ := (cut_iff h (sigmaOneCof_le h) s).mp hs
  obtain ⟨b, _, rfl⟩ := (cut_iff h (sigmaOneCof_le h) t).mp ht
  rw [point_mem, point_eq, point_mem]
  exact lt_trichotomy _ _

theorem starts_unique (e : D.Starts z t d) (u : D.Starts z s d) : t = s := by
  rcases compare_time (h := h) (D.starts_info e).1 (D.starts_info u).1 with m | eq | m
  · obtain ⟨_, v, _⟩ := D.values z t (D.starts_info e).1
    exact (D.not_before u m v (D.new_seen e v)).elim
  · exact eq
  · obtain ⟨_, v, _⟩ := D.values z s (D.starts_info u).1
    exact (D.not_before e m v (D.new_seen u v)).elim

theorem first (z : Obj β) (e : E d) : ∃! t, D.Starts z t d := by
  obtain ⟨u, P, r, m⟩ := (D.enumerates.exact_union z _).mp e
  let S := {t | ∃ A, D.packets z t A ∧ Mem d A}
  obtain ⟨t, ⟨A, a, b⟩, mn⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min
    S ⟨u, P, r, m⟩
  have ht := D.enumerates.domain _ _ _ a
  obtain ⟨V, v, _⟩ := D.values z t ht
  obtain ⟨H, g, _⟩ := D.histories z t ht
  have f : D.Starts z t d := by
    refine ⟨H, V, g, v, ?_, ?_⟩
    · rwa [(D.enumerates.total z t ht).unique (D.packet_stage v) a]
    · exact fun s hs m => mn s ⟨_, D.packet_stage (D.at_read g hs), m⟩ hs
  exact ⟨t, f, fun _ q => D.starts_unique q f⟩

theorem earlier (hs : Mem s t) (v : Value D.Next z t V) (b : Value D.Next z s B) :
    (High.field 1 V).val ⊆ (High.field 1 B).val := by
  obtain ⟨H, R, _, g, _, eq, _⟩ := D.unpack v
  intro x m
  let y := objOfMem (y := High.field 1 V) m
  have m' : Mem y (High.field 1 V) := m
  rw [eq, mem_nextLive] at m'
  rw [← D.read_at g hs b]
  exact m'.2.1 _ hs

theorem domain (v : Value D.Next z t V) (m : Mem y (High.field 1 V)) : Domain h κ y := by
  obtain ⟨_, _, _, _, _, eq, _⟩ := D.unpack v
  rw [eq, mem_nextLive] at m
  exact m.1

theorem layers {b : Obj β} (v : Value D.Next z t V) (e : Layer h κ y b) (nt : ¬Mem b t) :
    Mem y (High.field 1 V) := by
  induction t using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing V with
  | h t ih =>
    obtain ⟨H, R, _, g, _, eq, _⟩ := D.unpack v
    rw [eq, mem_nextLive]
    refine ⟨⟨b, e.1, e⟩, ?_, .inl ?_⟩
    · intro s hs
      exact ih s hs (D.at_read g hs) (fun m => nt
        (((isOrdinal_toZFSet _).mem g.2.1).isTransitive.mem_trans m hs))
    · intro u hu p
      exact nt (layer_unique h l hk p e ▸ hu)

def Lives (z i t X : Obj β) : Prop :=
  ∃ V, Value D.Next (Eval.pair i z) t V ∧ X = High.field 1 V

theorem live_map : OrdinalRecursion.Single.Live h κ D.Lives := by
  constructor
  · have c := @Term.coord (Obj β) 4
    have v := Term.last (v := coords (α := Obj β) 4)
    have value := D.value_native.apply (Term.last (v := Bind (coords 4))) (c 2).lift.lift v.lift
    have eq := Term.last.simple.eq (Eval.simple_pair (c 1).lift.lift.simple (c 0).lift.lift.simple)
    have read := (c 3).lift.simple.eq (simple_fst (simple_snd v.simple))
    apply ((((SigmaOne.matrix eq).conj value).ex).conj (SigmaOne.matrix read)).ex.congr
    intro w
    simp [Lives, High.field]
  · intro z i t ht
    obtain ⟨V, v, _⟩ := D.values (Eval.pair i z) t ht
    refine ⟨High.field 1 V, ⟨_, v, rfl⟩, ?_⟩
    rintro _ ⟨W, b, rfl⟩
    rw [b.unique D.single v]
  · rintro _ _ _ _ ⟨_, v, _⟩
    exact D.time v
  · rintro _ _ _ _ ⟨_, v, rfl⟩ _ m
    exact D.domain v m
  · rintro _ _ _ _ _ _ ⟨_, v, rfl⟩ ⟨_, w, rfl⟩ m
    exact D.earlier m w v
  · rintro _ _ _ _ ⟨_, v, rfl⟩ _ _ e nt
    exact D.layers v e nt

end

end OrdinalRecursion.Issue.Engine
