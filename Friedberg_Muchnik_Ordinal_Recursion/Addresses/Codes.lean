module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeTrace

namespace OrdinalRecursion.Addresses

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β κ t r x y i j a : Ordinal.{u}} {b q z w : Obj β}

noncomputable def address (t r x : Ordinal.{u}) : Ordinal.{u} :=
  Pairing.code (Pairing.code (Pairing.code t r) x) 2

theorem address_inj : address t r x = address i j a ↔ t = i ∧ r = j ∧ x = a := by
  simp only [address, code_inj, and_true, and_assoc]

theorem tag_lt (h : IsSuccLimit β) : (2 : Ordinal.{u}) < projectum β := by
  simpa only [Nat.cast_ofNat] using
    (natCast_lt_omega0 2).trans_le (omega0_le_of_isSuccLimit (projectum_limit h))

theorem address_lt (h : IsSuccLimit β) (l : CofBelow β)
    (ht : t < sigmaOneCof β) (hr : r < projectum β) (hx : x < projectum β) :
    address t r x < projectum β :=
  code_lt_projectum h (code_lt_projectum h (code_lt_projectum h (ht.trans l.1) hr) hx) (tag_lt h)

theorem tag_le (t r x : Ordinal.{u}) : 2 ≤ address t r x := right_le _ _

theorem address_strict (t r : Ordinal.{u}) : StrictMono (address t r) :=
  (code_strictMono_left 2).comp (code_strictMono_right _)

def Packed (h : IsSuccLimit β) (b q z w : Obj β) : Prop :=
  ∃ i, Cut (projectum β) i ∧ ∃ j, Cut (projectum β) j ∧
    Reads (projectum β) i b q ∧ Reads (projectum β) j i z ∧
    Reads (projectum β) w j (point h ((tag_lt h).trans_le (projectum_le h)))

theorem packed_iff (h : IsSuccLimit β) (l : CofBelow β) (ht : t < sigmaOneCof β)
    (hr : r < projectum β) (hx : x < projectum β) (w : Obj β) :
    Packed h (point h (ht.trans (l.1.trans (l.proper h))))
      (point h (hr.trans (l.proper h))) (point h (hx.trans (l.proper h))) w ↔
    (address t r x).toZFSet = w.val := by
  constructor
  · rintro ⟨u, _, v, _, ⟨m, _, em, et, er⟩, ⟨n, _, en, eu, ex⟩, k, _, ek, ev, tag⟩
    have a : Pairing.code t r = m := by
      rw [← (show (unpair m).1 = t from toZFSet_injective et),
        ← (show (unpair m).2 = r from toZFSet_injective er), code_unpair]
    have b : Pairing.code m x = n := by
      rw [← (show (unpair n).1 = m from toZFSet_injective (eu.trans em.symm)),
        ← (show (unpair n).2 = x from toZFSet_injective ex), code_unpair]
    have c : Pairing.code n 2 = k := by
      rw [← (show (unpair k).1 = n from toZFSet_injective (ev.trans en.symm)),
        ← (show (unpair k).2 = 2 from toZFSet_injective tag), code_unpair]
    rwa [address, a, b, c]
  · intro e
    have hi := code_lt_projectum h (ht.trans l.1) hr
    have hj := code_lt_projectum h hi hx
    refine ⟨point h (hi.trans (l.proper h)), (cut_point h _).mpr hi,
      point h (hj.trans (l.proper h)), (cut_point h _).mpr hj,
      ⟨_, hi, rfl, ?_, ?_⟩, ⟨_, hj, rfl, ?_, ?_⟩,
      ⟨_, address_lt h l ht hr hx, e, ?_, ?_⟩⟩
    all_goals simp only [address, unpair_code]; rfl

def Located (h : IsSuccLimit β) (b q w : Obj β) : Prop :=
  ∃ z, Cut (projectum β) z ∧ Packed h b q z w

def Layer (h : IsSuccLimit β) (κ : Ordinal.{u}) (w b : Obj β) : Prop :=
  Cut (sigmaOneCof β) b ∧ ∃ q, Cut κ q ∧ Located h b q w

def Row (h : IsSuccLimit β) (κ : Ordinal.{u}) (w q : Obj β) : Prop :=
  Cut κ q ∧ ∃ b, Cut (sigmaOneCof β) b ∧ Located h b q w

def Domain (h : IsSuccLimit β) (κ : Ordinal.{u}) (w : Obj β) : Prop :=
  ∃ b, Cut (sigmaOneCof β) b ∧ Layer h κ w b

section Bounded

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b q z w : Γ → Obj β}

theorem bounded_packed (h : IsSuccLimit β) (l : CofBelow β)
    (hb : Term v b) (hq : Term v q) (hz : Term v z) (hw : Term v w) :
    Bounded Mem v (fun s => Packed h (b s) (q s) (z s) (w s)) := by
  have hp := l.proper h
  let P := point h hp
  let tag := point h ((tag_lt h).trans_le (projectum_le h))
  have i := Term.last (v := v)
  exact (Term.param P).simple.bex ((Term.param P).simple.bex
    ((bounded_reads h hp i.lift hb.lift.lift hq.lift.lift).conj
      ((bounded_reads h hp .last i.lift hz.lift.lift).conj
        (bounded_reads h hp hw.lift.lift .last (.param tag)))))

theorem bounded_located (h : IsSuccLimit β) (l : CofBelow β)
    (hb : Term v b) (hq : Term v q) (hw : Term v w) :
    Bounded Mem v (fun s => Located h (b s) (q s) (w s)) :=
  (Term.param (point h (l.proper h))).simple.bex
    (bounded_packed h l hb.lift hq.lift .last hw.lift)

theorem bounded_layer (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (hw : Term v w) (hb : Term v b) :
    Bounded Mem v (fun s => Layer h κ (w s) (b s)) :=
  (Bounded.cut h (sigmaOneCof_le h) hb).conj
    ((Term.param (point h (hk.trans_lt (l.proper h)))).simple.bex
    (bounded_located h l hb.lift .last hw.lift))

theorem bounded_row (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (hw : Term v w) (hq : Term v q) :
    Bounded Mem v (fun s => Row h κ (w s) (q s)) :=
  (Bounded.cut h (hk.trans (projectum_le h)) hq).conj
    ((Term.param (point h (l.1.trans (l.proper h)))).simple.bex
      (bounded_located h l .last hq.lift hw.lift))

theorem bounded_domain (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (hw : Term v w) : Bounded Mem v (fun s => Domain h κ (w s)) :=
  (Term.param (point h (l.1.trans (l.proper h)))).simple.bex
    (bounded_layer h l hk hw.lift .last)

end Bounded

theorem layer_iff (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) :
    Layer h κ w b ↔ ∃ t < sigmaOneCof β, t.toZFSet = b.val ∧
      ∃ r < κ, ∃ x < projectum β, (address t r x).toZFSet = w.val := by
  have hp := l.proper h
  constructor
  · rintro ⟨hb, q, hq, z, hz, he⟩
    obtain ⟨t, ht, rfl⟩ := (cut_iff h (sigmaOneCof_le h) b).mp hb
    obtain ⟨r, hr, rfl⟩ := (cut_iff h (hk.trans hp.le) q).mp hq
    obtain ⟨x, hx, rfl⟩ := (cut_iff h hp.le z).mp hz
    exact ⟨t, ht, rfl, r, hr, x, hx, (packed_iff h l ht (hr.trans_le hk) hx _).mp he⟩
  · rintro ⟨t, ht, eb, r, hr, x, hx, he⟩
    have eq : b = point h (ht.trans_le (sigmaOneCof_le h)) := Subtype.ext eb.symm
    subst b
    exact ⟨(cut_point h _).mpr ht, point h (hr.trans (hk.trans_lt hp)), (cut_point h _).mpr hr,
      point h (hx.trans hp), (cut_point h _).mpr hx,
        (packed_iff h l ht (hr.trans_le hk) hx _).mpr he⟩

theorem row_iff (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) :
    Row h κ w q ↔ ∃ r < κ, r.toZFSet = q.val ∧
      ∃ t < sigmaOneCof β, ∃ x < projectum β, (address t r x).toZFSet = w.val := by
  have hp := l.proper h
  constructor
  · rintro ⟨hq, b, hb, z, hz, he⟩
    obtain ⟨t, ht, rfl⟩ := (cut_iff h (sigmaOneCof_le h) b).mp hb
    obtain ⟨r, hr, rfl⟩ := (cut_iff h (hk.trans hp.le) q).mp hq
    obtain ⟨x, hx, rfl⟩ := (cut_iff h hp.le z).mp hz
    exact ⟨r, hr, rfl, t, ht, x, hx, (packed_iff h l ht (hr.trans_le hk) hx _).mp he⟩
  · rintro ⟨r, hr, eq, t, ht, x, hx, he⟩
    have e : q = point h (hr.trans (hk.trans_lt hp)) := Subtype.ext eq.symm
    subst q
    exact ⟨(cut_point h _).mpr hr, point h (ht.trans_le (sigmaOneCof_le h)), (cut_point h _).mpr ht,
      point h (hx.trans hp), (cut_point h _).mpr hx,
        (packed_iff h l ht (hr.trans_le hk) hx _).mpr he⟩

theorem domain_iff (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) :
    Domain h κ w ↔ ∃ t < sigmaOneCof β, ∃ r < κ, ∃ x < projectum β,
      (address t r x).toZFSet = w.val := by
  constructor
  · rintro ⟨b, _, e⟩
    obtain ⟨t, ht, _, g⟩ := (layer_iff h l hk).mp e
    exact ⟨t, ht, g⟩
  · rintro ⟨t, ht, g⟩
    exact ⟨point h (ht.trans_le (sigmaOneCof_le h)), (cut_point h _).mpr ht,
      (layer_iff h l hk).mpr ⟨t, ht, rfl, g⟩⟩

theorem within (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) (e : Domain h κ w) :
    Cut (projectum β) w := by
  obtain ⟨t, ht, r, hr, x, hx, eq⟩ := (domain_iff h l hk).mp e
  exact mem_toZFSet_iff.mpr ⟨_, address_lt h l ht (hr.trans_le hk) hx, eq⟩

theorem internal_domain (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β) :
    Internal (Domain h κ) := by
  obtain ⟨D, he⟩ := Bounded.separate (p := Domain h κ)
    (bounded_domain h l hk (.coord 0)) (point h (l.proper h))
  exact ⟨D, fun w => (and_iff_right_of_imp (within h l hk)).symm.trans (he w).symm⟩

theorem block (h : IsSuccLimit β) (l : CofBelow β) (ht : t < sigmaOneCof β) (hr : r < projectum β) :
    InternalMap β (projectum β) (projectum β) (address t r) ∧
      Function.Injective (address t r) := by
  have hp := l.proper h
  refine ⟨InternalMap.of_bounded h hp hp (fun _ hx => address_lt h l ht hr hx) ?_,
    (address_strict t r).injective⟩
  intro Γ v z w hz hw
  have p := bounded_packed h l (.param (point h (ht.trans_le (sigmaOneCof_le h))))
    (.param (point h (hr.trans hp))) hz hw
  apply ((Bounded.cut h hp.le hz).conj p).congr
  intro s
  constructor
  · rintro ⟨cx, he⟩
    obtain ⟨x, hx, eq⟩ := (cut_iff h hp.le _).mp cx
    rw [eq] at he
    exact ⟨x, hx, congrArg Subtype.val eq.symm, (packed_iff h l ht hr hx _).mp he⟩
  · rintro ⟨x, hx, ex, ey⟩
    have eq : z s = point h (hx.trans hp) := Subtype.ext ex.symm
    rw [eq]
    exact ⟨(cut_point h _).mpr hx, (packed_iff h l ht hr hx _).mpr ey⟩

end

end OrdinalRecursion.Addresses
