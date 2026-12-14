module

public import Friedberg_Muchnik_Ordinal_Recursion.PairPayments

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
    {t : Labels h l ρ} {d : Displays h} {R : Run t d}
    {n : Tick β} {k y b q x i W s : Obj β}

theorem declared_support (u : R.Metadata) (f : R.Dynamics)
    (r : t.Declared (R.step n) (obj h (R.index n)) k y b q x) :
    ∃ U, d.ReadSupport l (R.step n).display q U := by
  obtain ⟨Y, rfl⟩ := of_block_cut h (u.below _ _ r.1)
  obtain ⟨Q, rfl⟩ := of_block_cut h (u.below _ _ r.2.2.1)
  obtain ⟨B, rfl⟩ := t.of_label_cut (declared_label u f r)
  have g : (R.step n).Candidate (blockObj h Y) (t.labelObj B) (blockObj h Q) ∨
      (R.step n).Eligible (blockObj h Y) (t.labelObj B) (blockObj h Q) := by
    rcases r.2.2.2.2 with ⟨_, v⟩ | ⟨_, ⟨_, _, v⟩ | ⟨_, v⟩ | ⟨_, v⟩ | ⟨_, _, v⟩⟩
    · exact .inl v.1
    · exact .inr (t.chosen_eligible (u.bound n) v)
    · exact .inr v.2.2.2.2.2.2.1
    · exact .inl v.2.1
    · exact .inr (t.chosen_eligible (u.bound n) v)
  rcases g with c | e
  · obtain ⟨_, _, _, _, p⟩ := (f.candidate _ _ _ _).mp c
    exact ⟨_, p.read_at u le_rfl⟩
  · obtain ⟨_, _, _, _, _, p⟩ := (f.eligible _ _ _ _).mp e
    exact ⟨_, p.1.read_at u p.1.slot.lt.le⟩

theorem slot_large (u : R.Metadata) (f : R.Dynamics)
    (live : Single.Live h (projectum β) R.live) (scale : RegularScale β R.scale)
    (r : t.RequestSlot d (R.step n) (obj h (R.index n)) k y b q x i W) :
    Batch.Large h l R.live R.scale R.z i (obj h (R.index n)) W := by
  obtain ⟨decl, m, side, w⟩ := r
  have mi := u.clock n i (toZFSet_subset_toZFSet_iff.mpr
    ((kappa_limit h).succ_lt ((kappa_limit h).succ_lt (kappa_limit h).pos)).le m)
  have mj := u.clock n _ (obj_cut h (R.index n))
  rcases w with rfl | ⟨a, U, ma, read, rfl, enable⟩
  · by_cases fin : t.Finishes k
    · exact t.default_large live scale (u.bound n) decl fin _ _
    obtain ⟨U, read⟩ := declared_support u f decl
    have z := t.assigned_large d (u.truth n) (u.tag_mem n) (u.time_mem n) mj mi side decl fin read
    have eq : k ≠ Eval.tag h 4 := fun p => fin (.inr p)
    rw [Labels.defaultSet, branch, ite_eq_right eq]
    exact large_weaken h l live scale (fun _ p => (mem_meet.mp p).2) z
  · rcases enable with ⟨_, big⟩ | ⟨nf, rfl⟩
    · obtain ⟨j, rfl⟩ := t.declared_tag decl
      exact (t.area_big_iff d (u.truth _) read ma mi (u.tag_mem n j.val)
        decl.2.2.2.1 decl.2.1 (u.time_mem n) (u.clock _ _ (t.eventBirth_cut _ _ _ _)) mj side).mp big
    · exact t.assigned_large d (u.truth n) (u.tag_mem n) (u.time_mem n) mj mi side decl nf read

variable {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
    {L : Single.LiveMap β} {O : Batch.Omissions β} {P : Single.Instruction β}
    {z : Obj β} {M : Single.Step β} {J : Batch.Responses β}
    {raw : Tick β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}

theorem Execution.all_requests (a : R.Execution E T L O P z A M J mat raw)
    (u : R.Metadata) (f : R.Dynamics) (scale : RegularScale β T)
    (hs : Mem s (High.fst (prepare h l (R.step n))))
    (rq : t.Request d (prepare h l (R.step n)) s (obj h (R.index n)) i W) :
    ∃! Y, J (raw n) s Y ∧ Y ≠ zeroObj h := by
  obtain ⟨_, _, _, _, _, p⟩ := t.request_cases d rq
  have big := slot_large u f (a.live.symm ▸ a.solution.env.live) (a.scale.symm ▸ scale) p
  rw [a.live, a.scale, a.descriptor] at big
  obtain ⟨_, _, _, _, _, _, _, m, _, _, eq, pass⟩ := a.stage n
  obtain ⟨⟨Y, y, single⟩, ans⟩ := a.solution.answer _ _ _ _ _ _ _ _ _ _ _
    (obj_cut _ _) pass m hs rq
  rw [eq]
  exact ⟨Y, ⟨y, (ans _ y).acts big⟩, fun _ v => single _ v.1⟩

end
end OrdinalRecursion.Long.Run
