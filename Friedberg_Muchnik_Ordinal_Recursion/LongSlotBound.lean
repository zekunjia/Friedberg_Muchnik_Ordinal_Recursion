module

public import Friedberg_Muchnik_Ordinal_Recursion.LongBox
public import Friedberg_Muchnik_Ordinal_Recursion.LongCodeUnique

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Pairing High

universe u

variable {β : Ordinal.{u}} {s t x y : Obj β}
    {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {X : Γ → Obj β} {U : Γ → Input β}

theorem slots_le (h : IsSuccLimit β) : Batch.width β ≤ projectum β := by
  unfold Batch.width
  split
  · exact le_rfl
  · exact d_le h

theorem slots_closed (h : IsSuccLimit β) (l : CofBelow β) : ClosedPairs (Batch.width β) := by
  unfold Batch.width
  split
  · exact fun _ _ => code_lt_projectum h
  · exact fun _ _ => code_lt_cardinal h (d_mCardinal h ((d_le h).trans_lt (l.proper h)))
      (omega0_le_of_isSuccLimit (d_limit h))

theorem slots_small (h : IsSuccLimit β) (c : Cut (Batch.width β) s) : Cut (projectum β) s :=
  toZFSet_subset_toZFSet_iff.mpr (slots_le h) c

theorem mem_small (c : Cut (projectum β) s) (m : Mem x s) : Cut (projectum β) x :=
  (isOrdinal_toZFSet (projectum β)).isTransitive.mem_trans m c

variable (h : IsSuccLimit β) (l : CofBelow β)

theorem packOrd_val {a b : Ordinal.{u}} (ha : a < projectum β) (hb : b < projectum β) :
    packOrd h l (point h (ha.trans (l.proper h))) (point h (hb.trans (l.proper h))) =
      point h ((code_lt_projectum h ha hb).trans (l.proper h)) := by
  have m := code_lt_projectum h ha hb
  have q := (reads_point h (ρ := projectum β) (m.trans (l.proper h))
    (ha.trans (l.proper h)) (hb.trans (l.proper h))).mpr ⟨m, rfl⟩
  exact (packOrd_read h l ((cut_point h _).mpr ha) ((cut_point h _).mpr hb)).unique q

theorem packOrd_mem (cs : Cut (projectum β) s) (ct : Cut (projectum β) t)
    (mx : Mem x s) (my : Mem y t) : Mem (packOrd h l x y) (packOrd h l s t) := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) x).mp (mem_small cs mx)
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (projectum_le h) y).mp (mem_small ct my)
  obtain ⟨c, hc, rfl⟩ := (cut_iff h (projectum_le h) s).mp cs
  obtain ⟨d, hd, rfl⟩ := (cut_iff h (projectum_le h) t).mp ct
  rw [packOrd_val h l ha hb, packOrd_val h l hc hd, point_mem]
  exact code_lt_rectangle ((point_mem h _ _).mp mx) ((point_mem h _ _).mp my)

theorem mem_packOrd (cs : Cut (projectum β) s) (ct : Cut (projectum β) t)
    (mx : Mem x s) : Mem x (packOrd h l s t) := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) s).mp cs
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (projectum_le h) t).mp ct
  rw [packOrd_val h l ha hb]
  exact toZFSet_subset_toZFSet_iff.mpr (left_le a b) mx

noncomputable def packBox : ℕ → Obj β → Obj β
  | 0, e => e
  | n+1, e => packOrd h l (fst e) (packBox n (snd e))

noncomputable def boxBound : ℕ → Obj β → Obj β
  | 0, a => a
  | n+1, a => packOrd h l a (boxBound n a)

theorem simple_packBox (n : ℕ) (x : Simple v X) :
    Simple v (fun w => packBox h l n (X w)) := by
  induction n generalizing X with
  | zero => exact x
  | succ n ih => exact simple_packOrd h l (simple_fst x) (ih (simple_snd x))

theorem simple_boxBound (n : ℕ) (x : Simple v X) :
    Simple v (fun w => boxBound h l n (X w)) := by
  induction n with
  | zero => exact x
  | succ n ih => exact simple_packOrd h l x ih

theorem boxBound_ok (n : ℕ) (c : Cut (Batch.width β) s) :
    Cut (Batch.width β) (boxBound h l n s) := by
  induction n with
  | zero => exact c
  | succ n ih => exact packOrd_cut h l (slots_closed h l) (slots_le h) c ih

theorem boxBound_small (n : ℕ) (c : Cut (projectum β) s) :
    Cut (projectum β) (boxBound h l n s) := by
  induction n with
  | zero => exact c
  | succ n ih => exact packOrd_small h l c ih

theorem boxBound_extends (n : ℕ) (c : Cut (projectum β) s) (m : Mem x s) :
    Mem x (boxBound h l n s) := by
  cases n with
  | zero => exact m
  | succ n => exact mem_packOrd h l c (boxBound_small h l n c) m

theorem packBox_mem (n : ℕ) (c : Cut (projectum β) s) (m : Mem x (Box n s)) :
    Mem (packBox h l n x) (boxBound h l n s) := by
  induction n generalizing x with
  | zero => exact m
  | succ n ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := productObj_iff.mp m
    rw [packBox, boxBound, fst_pair, snd_pair]
    exact packOrd_mem h l c (boxBound_small h l n c) ha (ih hb)

theorem packBox_inj (n : ℕ) (c : Cut (projectum β) s)
    (mx : Mem x (Box n s)) (my : Mem y (Box n s))
    (e : packBox h l n x = packBox h l n y) : x = y := by
  induction n generalizing x y with
  | zero => exact e
  | succ n ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := productObj_iff.mp mx
    obtain ⟨i, j, rfl, hi, hj⟩ := productObj_iff.mp my
    simp only [packBox, fst_pair, snd_pair] at e
    have z := boxBound_small h l n c
    obtain ⟨rfl, q⟩ := packOrd_inj (mem_small c ha) (mem_small z (packBox_mem h l n c hb))
      (mem_small c hi) (mem_small z (packBox_mem h l n c hj)) e
    rw [ih hb hj q]

noncomputable def slotBound (s : Obj β) := boxBound h l 6 s

noncomputable def prepare (u : Input β) := Eval.pair (slotBound h l u.bound) u.pack

theorem prepare_ok {u : Input β} (c : Cut (Batch.width β) u.bound) :
    Batch.Prepared (prepare h l u) := by
  simp only [Batch.Prepared, prepare, fst_pair, snd_pair, true_and]
  exact boxBound_ok h l 6 c

theorem simple_prepare (u : Input.SimpleFields v U) :
    Simple v (fun w => prepare h l (U w)) :=
  Eval.simple_pair (simple_boxBound h l 6 u.bound) u.pack

theorem prepare_inj {u v : Input β} (e : prepare h l u = prepare h l v) : u = v := by
  simpa only [Input.unpack_pack] using congrArg Input.unpack (Eval.pair_eq.mp e).2

end
end OrdinalRecursion.Long
