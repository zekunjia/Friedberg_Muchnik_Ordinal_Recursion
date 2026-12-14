module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.EventCodes
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Fields

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Pairing Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {a b x y : Obj β}

theorem packOrd_inj (ha : Cut (projectum β) a) (hb : Cut (projectum β) b)
    (hx : Cut (projectum β) x) (hy : Cut (projectum β) y)
    (e : packOrd h l a b = packOrd h l x y) : a = x ∧ b = y := by
  have r := packOrd_read h l ha hb
  rw [e] at r
  exact r.determines (packOrd_read h l hx hy)

theorem packOrd_small (h : IsSuccLimit β) (l : CofBelow β)
    (ha : Cut (projectum β) a) (hb : Cut (projectum β) b) :
    Cut (projectum β) (packOrd h l a b) :=
  packOrd_cut h l (fun _ _ => code_lt_projectum h) le_rfl ha hb

namespace Labels

variable (t : Labels h l ρ)

theorem label_small (i : Set.Iio ρ) : Cut (projectum β) (t.labelObj i) :=
  (cut_point h _).mpr (i.property.trans_le t.bound)

theorem tick_small (h : IsSuccLimit β) (n : StrictCofinalityIndex β) :
    Cut (projectum β) (obj h n) :=
  (cut_point h _).mpr (n.property.trans_le (kappa_spec h).1)

noncomputable def payload (e : Event β ρ) : Obj β :=
  packOrd h l (t.labelObj e.label) (packOrd h l (packOrd h l (obj h e.time) (obj h e.birth))
    (packOrd h l (obj h e.index) (boolObj h e.side)))

theorem payload_small (e : Event β ρ) : Cut (projectum β) (t.payload e) :=
  packOrd_small h l (t.label_small _) (packOrd_small h l
    (packOrd_small h l (tick_small h _) (tick_small h _))
    (packOrd_small h l (tick_small h _)
      (bit_cut h (omega0_le_of_isSuccLimit (projectum_limit h)) _)))

theorem inner_inj {e f : Event β ρ} (m : e.block = f.block)
    (z : t.innerCode e = t.innerCode f) : e = f := by
  have w := omega0_le_of_isSuccLimit (projectum_limit h)
  have a (d : Event β ρ) := packOrd_small h l (tick_small h d.time) (tick_small h d.birth)
  have b (d : Event β ρ) := packOrd_small h l (tick_small h d.index) (bit_cut h w d.side)
  have c (d : Event β ρ) := packOrd_small h l (a d) (b d)
  obtain ⟨k, s⟩ := packOrd_inj (tag_cut h w e.kind.val) (t.payload_small e)
    (tag_cut h w f.kind.val) (t.payload_small f) z
  obtain ⟨u, v⟩ := packOrd_inj (t.label_small e.label) (c e) (t.label_small f.label) (c f) s
  obtain ⟨r, q⟩ := packOrd_inj (a e) (b e) (a f) (b f) v
  obtain ⟨n, j⟩ := packOrd_inj (tick_small h e.time) (tick_small h e.birth)
    (tick_small h f.time) (tick_small h f.birth) r
  obtain ⟨g, i⟩ := packOrd_inj (tick_small h e.index) (bit_cut h w e.side)
    (tick_small h f.index) (bit_cut h w f.side) q
  have Eq : ∀ x y : Event β ρ, x.kind = y.kind → x.block = y.block → x.label = y.label →
      x.time = y.time → x.birth = y.birth → x.index = y.index → x.side = y.side → x = y := by
    rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩
    simp only [Event.mk.injEq]
    exact fun a b c d e f g => ⟨a, b, c, d, e, f, g⟩
  exact Eq e f (Fin.ext ((Eval.tag_eq h).mp k)) m ((t.labelObj_eq _ _).mp u)
    ((obj_eq h _ _).mp n) ((obj_eq h _ _).mp j) ((obj_eq h _ _).mp g) ((Short.bit_eq h _ _).mp i)

theorem outer_inj : Function.Injective t.outerCode := by
  have a (e : Event β ρ) : Cut (projectum β) (blockObj h e.block) :=
    (cut_point h _).mpr (e.block.property.trans_le (theta_le h (names h)))
  have b (e : Event β ρ) : Cut (projectum β) (t.innerCode e) :=
    toZFSet_subset_toZFSet_iff.mpr t.bound (t.inner_cut e)
  intro e f z
  obtain ⟨u, r⟩ := packOrd_inj (a e) (b e) (a f) (b f) z
  exact t.inner_inj ((blockObj_eq h _ _).mp u) r

theorem bit_inj {m n : StrictCofinalityIndex β} {a b : Set.Iio ρ}
    (z : t.bitCode m a = t.bitCode n b) :
    m = n ∧ a = b := by
  have g := tag_cut h (omega0_le_of_isSuccLimit (projectum_limit h)) 5
  obtain ⟨_, v⟩ := packOrd_inj g (packOrd_small h l (tick_small h m) (t.label_small a))
    g (packOrd_small h l (tick_small h n) (t.label_small b)) z
  obtain ⟨p, q⟩ := packOrd_inj (tick_small h m) (t.label_small a)
    (tick_small h n) (t.label_small b) v
  exact ⟨(obj_eq h _ _).mp p, (t.labelObj_eq _ _).mp q⟩

theorem inner_ne_bit (e : Event β ρ) (m : StrictCofinalityIndex β) (b : Set.Iio ρ) :
    t.innerCode e ≠ t.bitCode m b := by
  have w := omega0_le_of_isSuccLimit (projectum_limit h)
  intro z
  obtain ⟨p, _⟩ := packOrd_inj (tag_cut h w e.kind.val) (t.payload_small e)
    (tag_cut h w 5) (packOrd_small h l (tick_small h m) (t.label_small b)) z
  exact e.kind.isLt.ne ((Eval.tag_eq h).mp p)

end Labels
end
end OrdinalRecursion.Long
