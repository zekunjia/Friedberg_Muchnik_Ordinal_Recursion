module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Stabilization

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u
open Ordinal
open High (field)

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β}

theorem enrollment (i : Bool) (t e : Obj β) :
    ∃ k : CofinalityIndex β, k.val < kappa β ∧ ∃ a b j s N, ∀ n ≥ N, ∀ z U V w,
      Valid (level n) (ticket k i e z U V w a b t j s) := by
  obtain ⟨b, m⟩ := program_spec.2.onto (Eval.pair t e)
  obtain ⟨a, ha⟩ := (program_iff b _).1 m
  obtain ⟨r, hr, rfl⟩ := (cut_iff limit (projectum_le limit) _).1 (program_spec.2.domain _ _ m)
  obtain ⟨q, hq, le⟩ := width_spec.2 r hr
  let j : CofinalityIndex β := ⟨q, hq.trans_le block_le⟩
  obtain ⟨N, h⟩ := eligible_iff j hq
  obtain ⟨k, hk, g, _⟩ := (directory β).pack (tag i) (number j) (tag_cut i)
    ((cut_point limit _).2 hq)
  obtain ⟨s, hs⟩ := (split_spec.2 _ _ _).1 g
  obtain ⟨l, hl, rfl⟩ := (cut_iff limit (block_le.trans (sigmaOneCof_le limit)) _).1 hk
  let k : CofinalityIndex β := ⟨l, hl.trans_le block_le⟩
  let b := point (limit (β := β)) (hr.trans_le (projectum_le limit))
  refine ⟨k, hl, a, b, number j, s, N, fun n hn z U V w => ?_⟩
  obtain ⟨kr, er, _, _, _, _, _, ar, br, tr, jr, sr, tagr⟩ :=
    ticket_fields k i e z U V w a b t (number j) s
  unfold Valid
  rw [kr, er, ar, br, tr, jr, sr, tagr]
  exact ⟨ha, hk, hs, (h n hn b).2 (mt toZFSet_mem_toZFSet_iff.1 le.not_gt)⟩

theorem protection_exists (hp : Checked p) (U : Obj β) :
    ∃ N d, Mem d (run hp N) ∧ High.field 5 d = U ∧ Quiet hp (place d) N := by
  obtain ⟨k, hk, a, b, j, s, M, hv⟩ := enrollment false (tag false) U
  obtain ⟨N, q⟩ := stabilization hp k hk
  let r := ticket k false U zero zero U zero a b (tag false) j s
  obtain ⟨kr, er, _, _, _, vr, _, _, _, tr, _⟩ :=
    ticket_fields k false U zero zero U zero a b (tag false) j s
  have pr : place r = k := by
    unfold place
    dsimp only [r]
    rw [kr, index_number]
  have no : ¬ IsTest r := fun h => Bool.false_ne_true ((tag_zero false).1 (tr.symm.trans h))
  obtain ⟨L, l⟩ := level_cover r
  let n := max L (max M N)
  have nl : L ≤ n := le_max_left _ _
  have nm : M ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have nn : N ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have valid : Valid (level n) r := hv n nm _ _ _ _
  have hit : ∃ d, Mem d (run hp n) ∧ Same d r := by
    by_contra! bad
    have ready : Ready p (level n) (run hp n) r :=
      ⟨valid, .inr ⟨no, vr.trans er.symm, bad⟩⟩
    obtain ⟨d, f, e⟩ := winner (level_mono nl l) ready
    exact (q n nn d f).not_ge (e.trans pr.le)
  obtain ⟨d, hd, same⟩ := hit
  obtain ⟨_, _, f⟩ := previous hd
  obtain ⟨eq, t⟩ := f.valid.identifies valid same.2
  have nd : ¬ IsTest d := fun u => no (eq.symm.trans u)
  have pd := same.place_eq.trans pr
  refine ⟨N, d, q.earlier hd pd.le, (f.protect nd).2.1.trans (t.trans er), ?_⟩
  rwa [pd]

theorem settles (hp : Checked p) (U : Obj β) (i : Bool) :
    ∃ n, ∀ m ≥ n, ∀ x, Mem x U → Output hp i x → Entry (run hp m) i x := by
  obtain ⟨N, d, hd, rfl, q⟩ := protection_exists hp U
  obtain ⟨_, _, f⟩ := previous hd
  refine ⟨N, fun m hm x hx g => ?_⟩
  obtain ⟨s, r, hr, test, hi, rfl⟩ := g
  obtain ⟨n, _, a⟩ := previous hr
  rcases lt_or_ge n N with early | late
  · exact ⟨r, a.later (early.trans_le hm), test, hi, rfl⟩
  · have gt := (higher_iff f.valid a.valid).2 (q n late r a)
    exact ((a.test test).2.2.2.2.1 d (run_mono late hd) gt hx).elim

end OrdinalRecursion.HighOrdinal

end
