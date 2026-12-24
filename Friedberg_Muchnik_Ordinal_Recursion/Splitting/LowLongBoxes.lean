module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityCells
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Spec
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal ZFSet High Eval Schedule LowPriority Pairing
open Long (Box)

universe u

variable {β δ : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β} {a b x y : Obj β}

noncomputable def packOrd (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (x y : Obj β) : Obj β :=
  lookup h (source h l) fun z => Reads (projectum β) z x y

theorem simple_packOrd (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X Y : Γ → Obj β}
    (hx : Simple v X) (hy : Simple v Y) : Simple v (fun w => packOrd h l (X w) (Y w)) :=
  Simple.lookup h (Term.param (source h l)).simple (High.simple_matrix
    (p := Reads (projectum β)) (bounded_reads h (Matched.proper h l) (.coord 0) (.coord 1) (.coord 2))
    Term.last.simple hx.lift hy.lift)

theorem packOrd_read (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hx : Cut (projectum β) x) (hy : Cut (projectum β) y) :
    Reads (projectum β) (packOrd h l x y) x y := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h (projectum_le h) x).mp hx
  obtain ⟨b, n, rfl⟩ := (cut_iff h (projectum_le h) y).mp hy
  have r := code_lt_projectum h m n
  have q := (reads_point h (ρ := projectum β) (r.trans (Matched.proper h l))
    (m.trans (Matched.proper h l)) (n.trans (Matched.proper h l))).mpr ⟨r, rfl⟩
  rw [packOrd, lookup_eq h ((point_mem h _ _).mpr r) q (fun _ _ p => p.unique q)]
  exact q

theorem packOrd_cut (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (cl : ClosedPairs δ)
    (le : δ ≤ projectum β) (hx : Cut δ x) (hy : Cut δ y) :
    Cut δ (packOrd h l x y) := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h (le.trans (projectum_le h)) x).mp hx
  obtain ⟨b, n, rfl⟩ := (cut_iff h (le.trans (projectum_le h)) y).mp hy
  have r := cl _ _ m n
  have q := (reads_point h (ρ := projectum β) ((r.trans_le le).trans (Matched.proper h l))
    ((m.trans_le le).trans (Matched.proper h l)) ((n.trans_le le).trans (Matched.proper h l))).mpr
      ⟨r.trans_le le, rfl⟩
  rw [packOrd, lookup_eq h ((point_mem h _ _).mpr (r.trans_le le)) q (fun _ _ p => p.unique q)]
  exact (cut_point h _).mpr r

theorem packOrd_inj (ha : Cut (projectum β) a) (hb : Cut (projectum β) b)
    (hx : Cut (projectum β) x) (hy : Cut (projectum β) y)
    (e : packOrd h l a b = packOrd h l x y) : a = x ∧ b = y := by
  have r := packOrd_read h l ha hb
  rw [e] at r
  exact r.determines (packOrd_read h l hx hy)

theorem packOrd_small (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (ha : Cut (projectum β) a) (hb : Cut (projectum β) b) :
    Cut (projectum β) (packOrd h l a b) :=
  packOrd_cut h l (fun _ _ => code_lt_projectum h) le_rfl ha hb

theorem slots_closed (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) : ClosedPairs (Batch.width β) := by
  unfold Batch.width
  split
  · exact fun _ _ => code_lt_projectum h
  · exact fun _ _ => code_lt_cardinal h
      (projectumCof_mCardinal h ((projectumCof_le h).trans_lt (Matched.proper h l)))
      (omega0_le_of_isSuccLimit (projectumCof_limit h))

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X : Γ → Obj β} {s t : Obj β}
variable (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)

theorem packOrd_val {a b : Ordinal.{u}} (ha : a < projectum β) (hb : b < projectum β) :
    packOrd h l (point h (ha.trans (Matched.proper h l))) (point h (hb.trans (Matched.proper h l))) =
      point h ((code_lt_projectum h ha hb).trans (Matched.proper h l)) := by
  have m := code_lt_projectum h ha hb
  have q := (reads_point h (ρ := projectum β) (m.trans (Matched.proper h l))
    (ha.trans (Matched.proper h l)) (hb.trans (Matched.proper h l))).mpr ⟨m, rfl⟩
  exact (packOrd_read h l ((cut_point h _).mpr ha) ((cut_point h _).mpr hb)).unique q

theorem packOrd_mem (cs : Cut (projectum β) s) (ct : Cut (projectum β) t)
    (mx : Mem x s) (my : Mem y t) : Mem (packOrd h l x y) (packOrd h l s t) := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) x).mp (Cut.of_mem cs mx)
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (projectum_le h) y).mp (Cut.of_mem ct my)
  obtain ⟨c, hc, rfl⟩ := (cut_iff h (projectum_le h) s).mp cs
  obtain ⟨d, hd, rfl⟩ := (cut_iff h (projectum_le h) t).mp ct
  rw [packOrd_val h l ha hb, packOrd_val h l hc hd, point_mem]
  exact code_lt_rectangle ((point_mem h _ _).mp mx) ((point_mem h _ _).mp my)

noncomputable def packBox : ℕ → Obj β → Obj β
  | 0, e => e
  | n + 1, e => packOrd h l (fst e) (packBox n (snd e))

noncomputable def boxBound : ℕ → Obj β → Obj β
  | 0, a => a
  | n + 1, a => packOrd h l a (boxBound n a)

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
  | succ n ih => exact packOrd_cut h l (slots_closed h l) (Batch.width_le h) c ih

theorem boxBound_small (n : ℕ) (c : Cut (projectum β) s) :
    Cut (projectum β) (boxBound h l n s) := by
  induction n with
  | zero => exact c
  | succ n ih => exact packOrd_small h l c ih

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
    obtain ⟨rfl, q⟩ := packOrd_inj (Cut.of_mem c ha) (Cut.of_mem z (packBox_mem h l n c hb))
      (Cut.of_mem c hi) (Cut.of_mem z (packBox_mem h l n c hj)) e
    rw [ih hb hj q]

end OrdinalRecursion.Splitting.LowLong
