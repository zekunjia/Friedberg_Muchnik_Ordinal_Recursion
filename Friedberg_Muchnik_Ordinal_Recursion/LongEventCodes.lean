module

public import Friedberg_Muchnik_Ordinal_Recursion.LongLabelData
public import Friedberg_Muchnik_Ordinal_Recursion.Lookup

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Pairing Schedule

universe u

variable {β ρ δ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {x y : Obj β}

noncomputable def packOrd (h : IsSuccLimit β) (l : CofBelow β) (x y : Obj β) : Obj β :=
  lookup h (cap h l) fun z => Reads (projectum β) z x y

theorem simple_packOrd (h : IsSuccLimit β) (l : CofBelow β)
    {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {X Y : Γ → Obj β}
    (hx : Simple v X) (hy : Simple v Y) : Simple v (fun w => packOrd h l (X w) (Y w)) :=
  Simple.lookup h (Term.param (cap h l)).simple (High.simple_matrix
    (p := Reads (projectum β)) (bounded_reads h (l.proper h) (.coord 0) (.coord 1) (.coord 2))
    Term.last.simple hx.lift hy.lift)

theorem packOrd_read (h : IsSuccLimit β) (l : CofBelow β)
    (hx : Cut (projectum β) x) (hy : Cut (projectum β) y) :
    Reads (projectum β) (packOrd h l x y) x y := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h (projectum_le h) x).mp hx
  obtain ⟨b, n, rfl⟩ := (cut_iff h (projectum_le h) y).mp hy
  have r := code_lt_projectum h m n
  have q := (reads_point h (ρ := projectum β) (r.trans (l.proper h))
    (m.trans (l.proper h)) (n.trans (l.proper h))).mpr ⟨r, rfl⟩
  rw [packOrd, lookup_eq h ((point_mem h _ _).mpr r) q (fun _ _ p => p.unique q)]
  exact q

theorem packOrd_cut (h : IsSuccLimit β) (l : CofBelow β) (cl : ClosedPairs δ)
    (le : δ ≤ projectum β) (hx : Cut δ x) (hy : Cut δ y) :
    Cut δ (packOrd h l x y) := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h (le.trans (projectum_le h)) x).mp hx
  obtain ⟨b, n, rfl⟩ := (cut_iff h (le.trans (projectum_le h)) y).mp hy
  have r := cl _ _ m n
  have q := (reads_point h (ρ := projectum β) ((r.trans_le le).trans (l.proper h))
    ((m.trans_le le).trans (l.proper h)) ((n.trans_le le).trans (l.proper h))).mpr
      ⟨r.trans_le le, rfl⟩
  rw [packOrd, lookup_eq h ((point_mem h _ _).mpr (r.trans_le le)) q (fun _ _ p => p.unique q)]
  exact (cut_point h _).mpr r

theorem tag_cut (h : IsSuccLimit β) (w : ω ≤ δ) (i : ℕ) : Cut δ (Eval.tag h i) :=
  (cut_point h _).mpr ((natCast_lt_omega0 i).trans_le w)

theorem bit_cut (h : IsSuccLimit β) (w : ω ≤ δ) (i : Bool) : Cut δ (Short.bit h i) := by
  have s := omega0_pos.trans_le w
  cases i
  · exact (cut_point h h.pos).mpr s
  · exact (cut_point h (h.succ_lt h.pos)).mpr ((isSuccLimit_omega0.succ_lt omega0_pos).trans_le w)

namespace Labels

variable (t : Labels h l ρ)

noncomputable def innerAt (_ : Labels h l ρ) (kind label time birth index side : Obj β) : Obj β :=
  packOrd h l kind (packOrd h l label (packOrd h l (packOrd h l time birth)
    (packOrd h l index side)))

noncomputable def outerAt (kind block label time birth index side : Obj β) : Obj β :=
  packOrd h l block (t.innerAt kind label time birth index side)

noncomputable def bitAt (_ : Labels h l ρ) (m b : Obj β) : Obj β :=
  packOrd h l (Eval.tag h 5) (packOrd h l m b)

noncomputable def innerCode (e : Event β ρ) : Obj β :=
  t.innerAt (Eval.tag h e.kind.val) (t.labelObj e.label) (obj h e.time) (obj h e.birth)
    (obj h e.index) (Short.bit h e.side)

noncomputable def outerCode (e : Event β ρ) : Obj β :=
  t.outerAt (Eval.tag h e.kind.val) (blockObj h e.block) (t.labelObj e.label)
    (obj h e.time) (obj h e.birth) (obj h e.index) (Short.bit h e.side)

noncomputable def bitCode (m : Tick β) (b : Set.Iio ρ) : Obj β :=
  t.bitAt (obj h m) (t.labelObj b)

section

variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {k y b n r a i : Γ → Obj β}

theorem simple_innerAt (hk : Simple v k) (hb : Simple v b) (hn : Simple v n)
    (hr : Simple v r) (ha : Simple v a) (hi : Simple v i) :
    Simple v (fun w => t.innerAt (k w) (b w) (n w) (r w) (a w) (i w)) :=
  simple_packOrd h l hk (simple_packOrd h l hb (simple_packOrd h l (simple_packOrd h l hn hr)
    (simple_packOrd h l ha hi)))

theorem simple_outerAt (hk : Simple v k) (hy : Simple v y) (hb : Simple v b) (hn : Simple v n)
    (hr : Simple v r) (ha : Simple v a) (hi : Simple v i) :
    Simple v (fun w => t.outerAt (k w) (y w) (b w) (n w) (r w) (a w) (i w)) :=
  simple_packOrd h l hy (t.simple_innerAt hk hb hn hr ha hi)

theorem simple_bitAt (hn : Simple v n) (hb : Simple v b) :
    Simple v (fun w => t.bitAt (n w) (b w)) :=
  simple_packOrd h l (Term.param _).simple (simple_packOrd h l hn hb)

end

theorem inner_fits (e : Event β ρ) (cl : ClosedPairs δ) (le : δ ≤ projectum β)
    (low : OrdinalRecursion.kappa β ≤ δ) (m : e.label.val < δ) : Cut δ (t.innerCode e) := by
  have w := (omega0_le_of_isSuccLimit (kappa_limit h)).trans low
  have o (n : Tick β) : Cut δ (obj h n) := (cut_point h _).mpr (n.property.trans_le low)
  exact packOrd_cut h l cl le (tag_cut h w _) (packOrd_cut h l cl le ((cut_point h _).mpr m)
    (packOrd_cut h l cl le (packOrd_cut h l cl le (o _) (o _))
      (packOrd_cut h l cl le (o _) (bit_cut h w _))))

theorem bit_fits (n : Tick β) (b : Set.Iio ρ) (cl : ClosedPairs δ) (le : δ ≤ projectum β)
    (low : OrdinalRecursion.kappa β ≤ δ) (m : b.val < δ) : Cut δ (t.bitCode n b) :=
  packOrd_cut h l cl le (tag_cut h ((omega0_le_of_isSuccLimit (kappa_limit h)).trans low) _)
    (packOrd_cut h l cl le ((cut_point h _).mpr (n.property.trans_le low)) ((cut_point h _).mpr m))

theorem outer_fits (e : Event β ρ) (cl : ClosedPairs δ) (le : δ ≤ projectum β)
    (low : ρ ≤ δ) (m : e.block.val < δ) : Cut δ (t.outerCode e) :=
  packOrd_cut h l cl le ((cut_point h _).mpr m)
    (t.inner_fits e cl le (t.kappa.trans low) (e.label.property.trans_le low))

theorem inner_cut (e : Event β ρ) : Cut ρ (t.innerCode e) :=
  t.inner_fits e (fun _ _ => code_lt_cardinal h t.card t.infinite) t.bound t.kappa e.label.property

theorem bit_code_cut (n : Tick β) (b : Set.Iio ρ) : Cut ρ (t.bitCode n b) :=
  t.bit_fits n b (fun _ _ => code_lt_cardinal h t.card t.infinite) t.bound t.kappa b.property

theorem outer_cut (e : Event β ρ) : Cut (theta β) (t.outerCode e) :=
  t.outer_fits e (fun _ _ => code_lt_cardinal h (theta_mCardinal h l) (omega_le_theta h))
    (theta_le h (names h)) t.le e.block.property

end Labels
end
end OrdinalRecursion.Long
