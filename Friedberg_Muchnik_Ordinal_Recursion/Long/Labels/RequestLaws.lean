module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Columns
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Requests

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {u : Input β}
    {e s j k y b q x m a i W : Obj β}

theorem lastSupport_mem (v : Mem e (Box 6 s)) : Mem (lastSupport e) s := by
  have p {d : Obj β} {n : ℕ} (w : Mem d (Box (n + 1) s)) : Mem (snd d) (Box n s) := by
    obtain ⟨_, _, rfl, _, r⟩ := productObj_iff.mp w
    rwa [snd_pair]
  exact p (p (p (p (p (p v)))))

namespace Labels

variable (t : Labels h l ρ) (d : Displays h)

theorem declared_tag (p : t.Declared u j k y b q x) :
    ∃ n : Fin 5, k = Eval.tag h n.val := by
  rcases p.2.2.2.2 with ⟨e, _⟩ | ⟨_, ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩
  · exact ⟨0, e⟩
  · exact ⟨1, e⟩
  · exact ⟨2, e⟩
  · exact ⟨3, e⟩
  · exact ⟨4, e⟩

theorem request_cases (p : t.Request d (prepare h l u) s j i W) :
    ∃ k y b q x, t.RequestSlot d u j k y b q x i W := by
  rw [Request, unpack_prepare] at p
  obtain ⟨_, e, m, _, a, b, c, r⟩ := p
  refine ⟨_, _, _, _, _, a, b, c, ?_⟩
  rcases r with ⟨_, g⟩ | ⟨_, U, r, w, f⟩
  · exact .inl g
  · exact .inr ⟨_, U, lastSupport_mem m, r, w, f⟩

theorem request_of_order (cs : Cut (Batch.width β) u.bound) (mk : Mem k u.bound)
    (mm : Mem m u.bound) (ma : Mem a u.bound)
    (p : t.OrderFor d u j k y b q x m a i W) :
    ∃ s, Mem s (fst (prepare h l u)) ∧ t.Request d (prepare h l u) s j i W := by
  have c := slots_small h cs
  have v : Mem (requestKey k y b q x m a) (Box 6 u.bound) := by
    simp only [requestKey, Eval.triple, Box, pair_prod]
    exact ⟨mk, p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, mm, ma⟩
  refine ⟨packBox h l 6 (requestKey k y b q x m a), ?_, ?_⟩
  · rw [prepare, fst_pair]
    exact packBox_mem h l 6 c v
  · rw [Request, unpack_prepare]
    refine ⟨c, _, v, rfl, ?_⟩
    simp only [field, requestKey, Eval.triple, lastSupport, fst_pair, snd_pair]
    exact p

theorem request_exists (cs : Cut (Batch.width β) u.bound)
    (tag : ∀ n, Mem (Eval.tag h n) u.bound) (p : t.RequestSlot d u j k y b q x i W) :
    ∃ s, Mem s (fst (prepare h l u)) ∧ t.Request d (prepare h l u) s j i W := by
  obtain ⟨g, m, r, w⟩ := p
  obtain ⟨n, rfl⟩ := t.declared_tag g
  rcases w with e | ⟨a, U, u, v, f, b⟩
  · exact t.request_of_order d cs (tag _) (tag 0) (tag 0) ⟨g, m, r, .inl ⟨rfl, e⟩⟩
  · exact t.request_of_order d cs (tag _) (tag 1) u ⟨g, m, r, .inr ⟨rfl, U, v, f, b⟩⟩

theorem default_subset {z : Obj β} (g : Mem z (t.defaultSet u k y b x)) :
    Mem z (t.area u k y b x) := by
  by_cases a : k = Eval.tag h 4
  · subst k
    simp only [defaultSet, branch, ↓reduceIte, mem_column] at g
    simp only [area, eventBirth, branch, ↓reduceIte, t.region_four, mem_row]
    exact ⟨_, t.col_cut _ _, g⟩
  · simpa only [defaultSet, branch, a, ↓reduceIte] using g

theorem request_subset {d : Displays h} (p : t.RequestSlot d u j k y b q x i W) :
    ∀ a, Mem a W → Mem a (t.area u k y b x) := by
  rcases p.2.2.2 with rfl | ⟨_, _, _, _, rfl, _⟩
  · exact fun _ => t.default_subset
  · exact fun _ m => (mem_meet.mp m).2

end Labels
end
end OrdinalRecursion.Long
