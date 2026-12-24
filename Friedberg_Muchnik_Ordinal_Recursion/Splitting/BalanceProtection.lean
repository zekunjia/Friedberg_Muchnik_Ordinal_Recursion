module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceFirst

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

variable {d : Sheet.{u}} {Z' : Γ → Sheet.{u}}

variable {s : Bool}

theorem vote_side (e : side b = boolObj limit s) :
    d.vote b ↔ d.accept s b := by
  cases s
  · refine or_iff_left fun t => zero_ne_one limit (Eq.trans (Eq.symm e) t.1)
  · refine or_iff_right fun t => zero_ne_one limit (Eq.trans (Eq.symm t.1) e)

theorem hit_iff (e : side b = boolObj limit s) :
    hitSide s r b t ↔ Predicts r true b t := by
  have q : side b ≠ boolObj limit (!s) := by
    rw [e]
    cases s
    · exact zero_ne_one limit
    · exact (zero_ne_one limit).symm
  exact ⟨fun v => v.elim And.left (fun z => (z.2 e).elim), fun v => .inl ⟨v,q⟩⟩

theorem match_bit (c : Matches (Lost s) Yes b) (p : Mem a b) :
    agrees (Predicts r true a (sheet n).date) (Predicts b true a (sheet n).date) ↔
      (sheet n).same r a := by
  have u := (c.flag p (stamp_time n)).trans yes_iff
  change agrees _ (Predicts b true a (stamp n)) ↔ _
  rw [u]
  rfl

theorem match_first (c : Matches (Lost s) Yes b) (p : Included a b) :
    (sheet n).first b r a ↔ (sheet n).correctTo r a :=
  forall_congr' fun _ => forall_congr' fun m => match_bit c (p _ m)

theorem match_avoid (c : Matches (Lost s) Yes b) :
    (sheet n).avoid s b r ↔
    (∀ a, Mem a b → (sheet n).correctTo r a → ¬(sheet n).same r a →
      ¬hitSide s r a (stamp n)) ∧
    ((sheet n).correctTo r b → ¬Predicts r true b (stamp n)) := by
  unfold Sheet.avoid
  rw [match_first c (show Included b b from fun _ => id)]
  refine and_congr (forall_congr' fun a => forall_congr' fun m => ?_) Iff.rfl
  rw [match_first c (fun _ => below_first c.1 m), match_bit c m]
  rfl

theorem protects (c : Matches (Lost s) Yes b) (e : side b = boolObj limit s)
    (l : Mem r (sheet n).size) (v : (sheet n).vote b)
    (f : (sheet n).safe s b r t) (j : ¬Live b) : ¬Lost s (pair r t) := by
  intro g
  obtain ⟨m,rm,w,u,a,p,y⟩ := origin g
  have cr := (size n).of_mem l
  rcases row_cases cr c.1 with d|rfl|d
  · exact f.1 d ((c.2 false _ _ d w).mpr g)
  · exact j u
  have q := f.2 d
  rcases lt_trichotomy m n with k|rfl|k
  · exact q.1 ((previous s).mpr ⟨m,k,loses_now rm u a y w p⟩)

  · obtain ⟨z,h⟩ := (match_avoid c).mp (q.2 u a p)
    by_cases b₀ : (sheet m).correctTo r b
    · have o := h b₀
      have sel : (sheet m).selected r b := ⟨d,b₀,fun m => o (m.2 v)⟩
      exact o ((hit_iff e).mp ((selected_lose cr sel s).mp y))
    · obtain ⟨b',k,t,w⟩ := mismatch c.1 b₀
      exact z _ k t w ((selected_lose cr ⟨below_first cr d k,t,w⟩ s).mp y)
  · have f₀ := still_free a k
    have b₀ := spared a k l u
    have nt : ¬ Mem t (stamp n) := by
      obtain ⟨j,rfl⟩ := of_time w
      exact fun g => p ((obj_mem limit _ _).mpr (((obj_mem limit _ _).mp g).trans k))
    have h := (match_avoid c).mp (q.2 u f₀ nt)
    exact h.2 (fun x g => b₀ x (below_first cr d g)) ((b₀ b d).2 v)

theorem safe_of_no (c : Matches (Lost s) Yes b) (e : side b = boolObj limit s)
    (l : Mem r (sheet n).size) (w : Mem t time) (v : ¬(sheet n).vote b)
    (f : ¬Lost s (pair r t)) : (sheet n).safe s b r t := by
  refine ⟨fun h q => f ((c.2 false _ _ h w).mp q), fun d => ⟨?_,fun u a p => ?_⟩⟩
  · intro o
    obtain ⟨j,_,h⟩ := (previous s).mp o
    exact f ⟨j,h⟩
  have cr := (size n).of_mem l
  have h (x) (m : (sheet n).selected r x) : ¬ hitSide s r x (stamp n) :=
    fun g => f ⟨n,loses_now l u a ((selected_lose cr m s).mpr g) w p⟩
  apply (match_avoid c).mpr
  exact ⟨fun x k t q => h x ⟨below_first cr d k,t,q⟩,fun q z =>
    h b ⟨d,q,fun t => v (t.1 z)⟩ ((hit_iff e).mpr z)⟩

theorem eventual (h : Valid Q) (l : Mem b rows) (c : Mem z rows) :
    ∃ n, Mem b (sheet n).size ∧ Mem z (sheet n).size ∧ Mem Q (alphabet (sheet n).size) := by
  obtain ⟨U,d,y⟩ := h
  obtain ⟨i,p⟩ := below (show Mem U rows from d)
  obtain ⟨j,q⟩ := below l
  obtain ⟨k,m⟩ := below c
  let n := max i (max j k)
  have v := bound_mono (le_max_left i (max j k)) _ p
  refine ⟨n, bound_mono ((le_max_left ..).trans (le_max_right ..)) _ q,
    bound_mono ((le_max_right ..).trans (le_max_right ..)) _ m, ?_⟩
  exact (mem_words_iff (block_small (size n))).mpr
    (fun _ s => block_incl (U := U) (fun _ => below_first (size n) v) _ (y _ s))

end OrdinalRecursion.Splitting.Friedman.Balance
