module

public import Mathlib.Order.Basic
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Supports

namespace OrdinalRecursion.Priority

@[expose] public section

universe u

variable {α κ : Type u}

structure Ledger (α κ : Type u) where
  inside : α → Prop
  one : α
  response : Bool → κ → α → Prop

namespace Ledger

variable (L : Ledger α κ)

/-- Each `A i` consists of the elements in `L.inside` other than `L.one` that receive
no response on side `i`. A response at any stage excludes the element permanently. -/
def Accounts (A : Bool → α → Prop) : Prop :=
  ∀ i x, A i x ↔ L.inside x ∧ x ≠ L.one ∧ ∀ t, ¬ L.response i t x

variable [LinearOrder κ]

def Prior (i : Bool) (n : κ) (x : α) : Prop :=
  x = L.one ∨ ∃ t, t < n ∧ L.response i t x

def Pass (R : α → α → Prop) (i : Bool) (n : κ) (U V : α) : Prop :=
  (∀ x, R x U → L.inside x ∧ ¬ L.Prior i n x) ∧
  (∀ x, R x V → L.inside x → L.Prior i n x)

def NegativeBound (R : α → α → Prop) (A : Bool → α → Prop) : Prop :=
  ∀ i V, (∀ x, R x V → ¬ A i x) →
    ∃ n, ∀ x, R x V → L.inside x → L.Prior i n x

variable {L} {i : Bool} {n m : κ} {x U V : α}
  {R : α → α → Prop} {A : Bool → α → Prop}

theorem Prior.mono (h : L.Prior i n x) (hnm : n ≤ m) : L.Prior i m x := by
  rcases h with he | ⟨t, ht, hr⟩
  · exact Or.inl he
  · exact Or.inr ⟨t, lt_of_lt_of_le ht hnm, hr⟩

theorem Accounts.not_prior (ha : L.Accounts A) (hx : A i x) : ¬ L.Prior i n x := by
  obtain ⟨_, hne, hresp⟩ := (ha _ _).mp hx
  rintro (he | ⟨t, _, hr⟩)
  · exact hne he
  · exact hresp t hr

omit [LinearOrder κ] in
theorem Accounts.omitted (ha : L.Accounts A) (h : L.response i n x) : ¬ A i x :=
  fun hx => ((ha _ _).mp hx).2.2 _ h

omit [LinearOrder κ] in
theorem Accounts.response_of_absent (ha : L.Accounts A)
    (hin : L.inside x) (hne : x ≠ L.one) (hx : ¬ A i x) :
    ∃ t, L.response i t x := by
  by_contra h
  exact hx ((ha _ _).mpr ⟨hin, hne, fun t ht => h ⟨t, ht⟩⟩)

theorem NegativeBound.late_pass (hb : L.NegativeBound R A) (ha : L.Accounts A)
    (h : H R (A i) U V) : ∃ n, ∀ m, n ≤ m → L.Pass R i m U V := by
  obtain ⟨n, hn⟩ := hb i V h.2
  refine ⟨n, fun m hnm => ⟨?_, ?_⟩⟩
  · intro x hx
    exact ⟨((ha i x).mp (h.1 x hx)).1, ha.not_prior (h.1 x hx)⟩
  · exact fun x hx hpx => (hn x hx hpx).mono hnm

theorem Pass.advance (hp : L.Pass R i n U V) (hnm : n ≤ m)
    (hgap : ∀ t, n ≤ t → t < m → ∀ x, ¬ L.response i t x) :
    L.Pass R i m U V := by
  refine ⟨fun x hx => ⟨(hp.1 x hx).1, ?_⟩, fun x hx hpx => (hp.2 x hx hpx).mono hnm⟩
  rintro (he | ⟨t, ht, hr⟩)
  · exact (hp.1 x hx).2 (Or.inl he)
  · rcases lt_or_ge t n with hlt | hge
    · exact (hp.1 x hx).2 (Or.inr ⟨t, hlt, hr⟩)
    · exact hgap t hge ht x hr

theorem Pass.preserve (hp : L.Pass R i m U V) (ha : L.Accounts A)
    (hfuture : ∀ t, m ≤ t → ∀ x, R x U → ¬ L.response i t x) :
    H R (A i) U V := by
  constructor
  · intro x hx
    obtain ⟨hin, hprior⟩ := hp.1 x hx
    refine (ha i x).mpr ⟨hin, fun he => hprior (Or.inl he), ?_⟩
    intro t hr
    rcases lt_or_ge t m with hlt | hge
    · exact hprior (Or.inr ⟨t, hlt, hr⟩)
    · exact hfuture t hge x hx hr
  · intro x hx hA
    exact ha.not_prior hA (hp.2 x hx ((ha i x).mp hA).1)

def DisplayRule (L : Ledger α κ) (R : α → α → Prop) (earlier : α → α → Prop) : Prop :=
  ∀ i V, ∃ n, ∀ m, n ≤ m → ∀ x, R x V → L.inside x → ¬ L.Prior i m x →
    (∀ y, earlier y x → R y V → L.inside y → L.Prior i m y) → ¬ L.response i m x

theorem DisplayRule.negativeBound {earlier : α → α → Prop}
    (hd : L.DisplayRule R earlier) (ha : L.Accounts A)
    (hw : WellFounded earlier) (ht : WellFounded ((· < ·) : κ → κ → Prop)) :
    L.NegativeBound R A := by
  intro i V hneg
  obtain ⟨n, hn⟩ := hd i V
  refine ⟨n, ?_⟩
  intro x
  induction x using hw.induction with
  | h x smaller =>
    intro hx hin
    by_contra hprior
    obtain ⟨t, hr⟩ := ha.response_of_absent hin (fun e => hprior (Or.inl e)) (hneg x hx)
    induction t using ht.induction with
    | h t before =>
      rcases lt_or_ge t n with hlt | hge
      · exact hprior (Or.inr ⟨t, hlt, hr⟩)
      · refine hn t hge x hx hin ?_ (fun y hy hv hp => (smaller y hy hv hp).mono hge) hr
        rintro (he | ⟨s, hs, hresp⟩)
        · exact hprior (Or.inl he)
        · exact before s hs hresp

end Ledger

section Injury

variable [LinearOrder κ]

def Recurrent (born injury : κ → Prop) : Prop :=
  ∀ n, ∃ t, n ≤ t ∧ ∃ b, b ≤ t ∧ born b ∧ ∀ s, b < s → s < t → ¬ injury s

theorem permanent_birth {born injury : κ → Prop} (hr : Recurrent born injury)
    (hb : ∃ n, ∀ t, n ≤ t → ¬ injury t) :
    ∃ b, born b ∧ ∀ t, b < t → ¬ injury t := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨t, hnt, b, _, hborn, hactive⟩ := hr n
  refine ⟨b, hborn, fun s hbs => ?_⟩
  rcases lt_or_ge s t with hst | hts
  · exact hactive s hbs hst
  · exact hn s (le_trans hnt hts)

theorem bounded_injuries {β : Type u} [LinearOrder β]
    (wf : WellFounded ((· < ·) : β → β → Prop)) (later : ∀ n : κ, ∃ t, n < t)
    (finish : β → κ → Prop)
    (erase : ∀ b m n, m < n → finish b m → finish b n →
      ∃ a t, a < b ∧ m < t ∧ t < n ∧ finish a t)
    (collect : ∀ b, (∀ a, a < b → ∃ n, ∀ t, n ≤ t → ¬ finish a t) →
      ∃ n, ∀ a, a < b → ∀ t, n ≤ t → ¬ finish a t) :
    ∀ b, ∃ n, ∀ a, a < b → ∀ t, n ≤ t → ¬ finish a t := by
  have each : ∀ b, ∃ n, ∀ t, n ≤ t → ¬ finish b t := by
    intro b
    induction b using wf.induction with
    | h b ih =>
      obtain ⟨n, hn⟩ := collect b ih
      by_cases he : ∃ t, n ≤ t ∧ finish b t
      · obtain ⟨t, hnt, ht⟩ := he
        obtain ⟨s, hts⟩ := later t
        refine ⟨s, ?_⟩
        intro r hsr hr
        obtain ⟨a, u, hab, htu, _, hu⟩ := erase b t r (lt_of_lt_of_le hts hsr) ht hr
        exact hn a hab u (le_trans hnt htu.le) hu
      · exact ⟨n, fun t ht hf => he ⟨t, ht, hf⟩⟩
  exact fun b => collect b (fun a _ => each a)

end Injury

end

end OrdinalRecursion.Priority
