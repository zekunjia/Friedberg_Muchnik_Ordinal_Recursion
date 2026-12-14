module

public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Core
public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Schedule

namespace OrdinalRecursion.Priority

@[expose] public section

universe u

variable {α κ : Type u}

structure ShortData (α κ : Type u) where
  ledger : Ledger α κ
  address : α → Prop
  row : κ → α
  rowOf : α → κ
  clock : Clock κ
  auxiliary : κ → κ
  enabled : κ → κ → Prop
  decode : κ → α → α → α → Prop
  matrix : α → α → α → α → α → Prop
  group : κ → κ
  side : κ → Bool
  code : κ → α
  born : κ → Prop
  owner : κ → κ
  visited : κ → Prop
  marker : κ → κ
  primary : κ → Prop
  finish : κ → κ → α → α → Prop

namespace ShortData

variable (S : ShortData α κ)

def source (b : κ) : Bool := S.side (S.group (S.owner b))

def input (b : κ) : α := S.row (S.marker b)

def Finished (b : κ) : Prop := ∃ t U V, S.finish b t U V

variable [LinearOrder κ]

def Enrolled (a : κ) : Prop := ∃ n, ∀ t, n ≤ t → S.enabled a t

def key (a q : κ) : κ := S.clock.pair (S.clock.pair (S.group a) (S.auxiliary a)) q

def Visit (a q n m : κ) : Prop := S.enabled a n ∧ S.clock.Slots (S.key a q) n m

def Slot (b n m : κ) (U V : α) : Prop :=
  ∃ q w, S.Visit (S.owner b) q n m ∧ S.decode q U V w ∧
    S.matrix (S.code (S.owner b)) (S.input b) U V w

def AtIndex (j a t : κ) : Prop :=
  ∃ b U V, S.finish b t U V ∧ S.group (S.owner b) = j ∧ S.auxiliary (S.owner b) = a

def Injury (a t : κ) : Prop :=
  ∃ b U V, S.finish b t U V ∧ S.group (S.owner b) < S.group a

def Stable (b : κ) : Prop := ∀ t, b < t → ¬ S.Injury (S.owner b) t

def MarkerCut (n r : κ) : Prop :=
  ∀ t, t < n → (S.visited t → S.marker t < r) ∧
    ∀ i x, S.ledger.response i t x → S.rowOf x < r

structure Laws (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (qual : α → Prop) (A : Bool → α → Prop) : Prop where
  accounts : S.ledger.Accounts A
  row_iff : ∀ x r, R x (S.row r) ↔ S.address x ∧ S.rowOf x = r
  address_ok : ∀ x, S.address x → S.ledger.inside x ∧ x ≠ S.ledger.one
  row_qual : ∀ r, qual (S.row r)
  representatives : ∀ V, ∃ C, (∀ x, R x C → R x V ∧ S.address x) ∧
    (∀ x, R x V → S.address x → ∃ y, R y C ∧ S.rowOf x = S.rowOf y) ∧
    ∀ x y, R x C → R y C → S.rowOf x = S.rowOf y → x = y
  exclusions : ∀ C, (∀ x, R x C → S.address x) →
    (∀ x y, R x C → R y C → S.rowOf x = S.rowOf y → x = y) →
    ∃ n, ∀ i t, n ≤ t → ∀ x, R x C → ¬ S.ledger.response i t x
  enrolled_cover : ∀ i e, ∃ a, S.Enrolled a ∧ S.side (S.group a) = i ∧ S.code a = e
  clock_laws : S.clock.Laws
  decode_onto : ∀ U V w, ∃ q, S.decode q U V w
  evaluator : ∀ e P U V, T e P empty U V ↔ ∃ w, S.matrix e P U V w
  inspection : ∀ a q t m, S.Visit a q t m →
    ∃ b, b ≤ t ∧ (S.born b ∧ S.owner b = a) ∧ ∀ s, b < s → s < t → ¬ S.Injury a s
  label_code : ∀ b, S.born b →
    S.owner b = S.clock.pair (S.group (S.owner b)) (S.auxiliary (S.owner b))
  collection : ∀ a, S.Enrolled a → GroupCollection S.AtIndex (S.group a)
  erasure : ∀ b c s t U V W Z, S.finish b s U V → S.finish c t W Z →
    S.owner b = S.owner c → s < t → ∃ v, s < v ∧ v < t ∧ S.Injury (S.owner b) v
  birth_visit : ∀ b, S.born b → S.visited b
  marker_rule : ∀ n, S.visited n → S.MarkerCut n (S.marker n)
  located : ∀ i t x, S.ledger.response i t x → S.address x
  action_kind : ∀ i t x, S.ledger.response i t x →
    S.primary t ∨ ∃ b U V, S.finish b t U V ∧ S.source b = i ∧ S.rowOf x = S.marker b
  primary_region : ∀ i t x, S.primary t → S.ledger.response i t x →
    S.visited t ∧ S.marker t < S.rowOf x
  attempt : ∀ b t m U V, S.born b → b ≤ t →
    (∀ s, b < s → s < t → ¬ S.Injury (S.owner b) s) →
    (∀ s, s < t → ∀ W Z, ¬ S.finish b s W Z) →
    S.Slot b t m U V → T (S.code (S.owner b)) (S.input b) empty U V →
    S.ledger.Pass R (!S.source b) t U V →
    (∃ x, R x U ∧ S.ledger.response (!S.source b) t x) ∨
      S.finish b m U V
  reserve_action : ∀ b m U V, S.finish b m U V →
    S.born b ∧ (∃ n, b ≤ n ∧ S.Slot b n m U V ∧ S.ledger.Pass R (!S.source b) n U V ∧
      ∀ x, ¬ S.ledger.response (!S.source b) n x) ∧
    (∃ x, R x (S.input b) ∧ S.ledger.response (S.source b) m x) ∧
    ∀ x, ¬ S.ledger.response (!S.source b) m x
  surviving : ∀ b m U V, S.finish b m U V →
    ∀ s, b < s → s < m → ¬ S.Injury (S.owner b) s
  primary_protect : ∀ b m U V, S.finish b m U V → ∀ t, m < t →
    (∀ s, m < s → s < t → ¬ S.Injury (S.owner b) s) →
    S.primary t → ∀ x, R x U → ¬ S.ledger.response (!S.source b) t x
  reserve_protect : ∀ b m U V, S.finish b m U V → ∀ c t W Z, S.finish c t W Z →
    m < t → (∀ s, m < s → s < t → ¬ S.Injury (S.owner b) s) →
    S.group (S.owner b) < S.group (S.owner c) →
    ∀ x, R x U → ¬ S.ledger.response (!S.source b) t x

variable {S} {R : α → α → Prop} {T : α → α → α → α → α → Prop}
  {empty : α} {qual : α → Prop} {A : Bool → α → Prop}
  {b c t s : κ} {i j : Bool} {x y : α}

namespace Laws

variable (h : S.Laws R T empty qual A)
include h

theorem visit (a q n : κ) (hen : S.Enrolled a) : ∃ t m, n ≤ t ∧ S.Visit a q t m := by
  obtain ⟨cut, hcut⟩ := hen
  obtain ⟨t, m, ht, hs⟩ := h.clock_laws.recur (S.key a q) (max cut n)
  exact ⟨t, m, le_trans (le_max_right cut n) ht, hcut t (le_trans (le_max_left cut n) ht), hs⟩

theorem recurrent (a : κ) (hen : S.Enrolled a) :
    Recurrent (fun b => S.born b ∧ S.owner b = a) (S.Injury a) := by
  intro n
  obtain ⟨t, m, ht, hs⟩ := h.visit a n n hen
  exact ⟨t, ht, h.inspection a n t m hs⟩

theorem scheduled (b : κ) (hen : S.Enrolled (S.owner b)) (U V : α)
    (ht : T (S.code (S.owner b)) (S.input b) empty U V) (n : κ) :
    ∃ t m, n ≤ t ∧ S.Slot b t m U V := by
  obtain ⟨w, hw⟩ := (h.evaluator _ _ _ _).mp ht
  obtain ⟨q, hq⟩ := h.decode_onto U V w
  obtain ⟨t, m, hnt, hs⟩ := h.visit (S.owner b) q n hen
  exact ⟨t, m, hnt, q, w, hs, hq, hw⟩

theorem reserve (b m : κ) (U V : α) (hf : S.finish b m U V) :
    S.born b ∧ b < m ∧ T (S.code (S.owner b)) (S.input b) empty U V ∧
    (∃ n, n < m ∧ S.ledger.Pass R (!S.source b) n U V ∧
      ∀ t, n ≤ t → t < m → ∀ x, ¬ S.ledger.response (!S.source b) t x) ∧
    (∃ x, R x (S.input b) ∧ S.ledger.response (S.source b) m x) ∧
    ∀ x, ¬ S.ledger.response (!S.source b) m x := by
  obtain ⟨hb, ⟨n, hbn, ⟨q, w, hs, _, hw⟩, hp, hz⟩, hr, ht⟩ :=
    h.reserve_action b m U V hf
  obtain ⟨hnm, hnext⟩ := hs.2.consecutive h.clock_laws
  refine ⟨hb, lt_of_le_of_lt hbn hnm, (h.evaluator _ _ _ _).mpr ⟨w, hw⟩,
    ⟨n, hnm, hp, ?_⟩, hr, ht⟩
  intro t hnt htm
  rcases eq_or_lt_of_le hnt with he | hl
  · exact he ▸ hz
  · exact ((not_lt_of_ge (hnext t hl)) htm).elim

theorem once (b m n : κ) (U V W Z : α) (hf : S.finish b m U V)
    (hg : S.finish b n W Z) : m = n := by
  rcases lt_trichotomy m n with hlt | he | hgt
  · obtain ⟨t, hmt, htn, hinj⟩ := h.erasure b b m n U V W Z hf hg rfl hlt
    exact (h.surviving b n W Z hg t (lt_trans (h.reserve _ _ _ _ hf).2.1 hmt) htn hinj).elim
  · exact he
  · obtain ⟨t, hnt, htm, hinj⟩ := h.erasure b b n m W Z U V hg hf rfl hgt
    exact (h.surviving b m U V hf t (lt_trans (h.reserve _ _ _ _ hg).2.1 hnt) htm hinj).elim

theorem injury_bound (a : κ) (hen : S.Enrolled a) :
    ∃ n, ∀ t, n ≤ t → ¬ S.Injury a t := by
  have between : ∀ j u s t, s < t → S.AtIndex j u s → S.AtIndex j u t →
      ∃ v, s < v ∧ v < t ∧ Higher S.AtIndex j v := by
    rintro j u s t hst ⟨b, U, V, hb, hj, hu⟩ ⟨c, W, Z, hc, hj', hu'⟩
    have he : S.owner b = S.owner c :=
      (h.label_code b (h.reserve _ _ _ _ hb).1).trans
        ((congrArg₂ S.clock.pair (hj.trans hj'.symm) (hu.trans hu'.symm)).trans
          (h.label_code c (h.reserve _ _ _ _ hc).1).symm)
    obtain ⟨v, hsv, hvt, d, P, N, hd, hlt⟩ := h.erasure b c s t U V W Z hb hc he hst
    exact ⟨v, hsv, hvt, _, _, hj ▸ hlt, d, P, N, hd, rfl, rfl⟩
  obtain ⟨n, hn⟩ := group_bounds h.clock_laws.well_order (h.collection a hen) between
  refine ⟨n, ?_⟩
  rintro t ht ⟨b, U, V, hb, hlt⟩
  exact hn t ht ⟨_, _, hlt, b, U, V, hb, rfl, rfl⟩

theorem marker_increases (b c : κ) (hb : S.born b) (hc : S.born c) (hbc : b < c) :
    S.marker b < S.marker c :=
  (h.marker_rule c (h.birth_visit c hc) b hbc).1 (h.birth_visit b hb)

theorem new_birth (b : κ) (hb : S.born b) (i : Bool) (t : κ) (x : α)
    (htb : t < b) (hx : S.ledger.response i t x) : S.rowOf x < S.marker b :=
  (h.marker_rule b (h.birth_visit b hb) t htb).2 i x hx

theorem primary_fresh (i : Bool) (t : κ) (x : α) (hp : S.primary t)
    (hx : S.ledger.response i t x) :
    (∀ b, S.born b → b ≤ t → S.marker b < S.rowOf x) ∧
    ∀ j s y, s < t → S.ledger.response j s y → S.rowOf y < S.rowOf x := by
  obtain ⟨hv, hr⟩ := h.primary_region i t x hp hx
  constructor
  · intro b hb hbt
    rcases eq_or_lt_of_le hbt with he | hlt
    · exact he.symm ▸ hr
    · exact lt_trans ((h.marker_rule t hv b hlt).1 (h.birth_visit b hb)) hr
  · intro j s y hst hy
    exact lt_trans ((h.marker_rule t hv s hst).2 j y hy) hr

theorem birth_inj (hb : S.born b) (hc : S.born c) (he : S.marker b = S.marker c) :
    b = c := by
  rcases lt_trichotomy b c with hlt | heq | hgt
  · exact ((h.marker_increases b c hb hc hlt).ne he).elim
  · exact heq
  · exact ((h.marker_increases c b hc hb hgt).ne he.symm).elim

theorem birth_action (hb : S.born b) (hx : S.ledger.response i t x)
    (he : S.rowOf x = S.marker b) : ∃ U V, S.finish b t U V := by
  rcases lt_or_ge t b with hlt | hge
  · exact ((h.new_birth b hb i t x hlt hx).ne he).elim
  rcases h.action_kind i t x hx with hp | ⟨c, U, V, hf, _, hr⟩
  · exact (((h.primary_fresh i t x hp hx).1 b hb hge).ne he.symm).elim
  · have hc := (h.reserve c t U V hf).1
    have hbc := h.birth_inj hb hc (he.symm.trans hr)
    exact ⟨U, V, hbc.symm ▸ hf⟩

theorem earlier_row_ne (hx : S.ledger.response i s x) (hy : S.ledger.response j t y)
    (hst : s < t) : S.rowOf x ≠ S.rowOf y := by
  intro he
  rcases h.action_kind j t y hy with hp | ⟨b, U, V, hf, _, hr⟩
  · exact ((h.primary_fresh j t y hp hy).2 i s x hst hx).ne he
  · obtain ⟨W, Z, hg⟩ := h.birth_action (h.reserve b t U V hf).1 hx (he.trans hr)
    exact hst.ne (h.once b s t W Z U V hg hf)

theorem one_action_per_row (hx : S.ledger.response i s x) (hy : S.ledger.response j t y)
    (he : S.rowOf x = S.rowOf y) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact (h.earlier_row_ne hx hy hlt he).elim
  · exact heq
  · exact (h.earlier_row_ne hy hx hgt he.symm).elim

theorem negativeBound : S.ledger.NegativeBound R A := by
  intro i V hv
  obtain ⟨C, hsub, hrep, hinj⟩ := h.representatives V
  obtain ⟨n, hn⟩ := h.exclusions C (fun x hx => (hsub x hx).2) hinj
  refine ⟨n, ?_⟩
  intro x hx hpx
  by_cases he : x = S.ledger.one
  · exact Or.inl he
  obtain ⟨s, hs⟩ := h.accounts.response_of_absent hpx he (hv x hx)
  obtain ⟨y, hy, hrow⟩ := hrep x hx (h.located i s x hs)
  obtain ⟨hyV, hya⟩ := hsub y hy
  obtain ⟨hpy, hne⟩ := h.address_ok y hya
  obtain ⟨t, ht⟩ := h.accounts.response_of_absent hpy hne (hv y hyV)
  have hst := h.one_action_per_row hs ht hrow
  have htn : t < n := lt_of_not_ge (fun hnt => hn i t hnt y hy ht)
  exact Or.inr ⟨s, hst.symm ▸ htn, hs⟩

theorem preserve {m : κ} {U V : α} (hs : S.Stable b) (hf : S.finish b m U V) :
    H R (A (!S.source b)) U V := by
  obtain ⟨_, hbm, _, ⟨n, hnm, hp, hgap⟩, _, hsame⟩ := h.reserve b m U V hf
  apply (hp.advance hnm.le hgap).preserve h.accounts
  intro t hmt x hx hr
  rcases eq_or_lt_of_le hmt with he | hlt
  · exact hsame x (he.symm ▸ hr)
  have survives : ∀ s, m < s → s < t → ¬ S.Injury (S.owner b) s :=
    fun s hms _ => hs s (lt_trans hbm hms)
  rcases h.action_kind _ t x hr with hprimary | ⟨c, W, Z, hc, hside, _⟩
  · exact h.primary_protect b m U V hf t hlt survives hprimary x hx hr
  · rcases lt_trichotomy (S.group (S.owner c)) (S.group (S.owner b)) with hhi | heq | hlo
    · exact hs t (lt_trans hbm hlt) ⟨c, W, Z, hc, hhi⟩
    · have he : S.source c = S.source b := congrArg S.side heq
      exact (Bool.not_eq_self _).mp (hside.symm.trans he)
    · exact h.reserve_protect b m U V hf c t W Z hc hlt survives hlo x hx hr

theorem finish (hs : S.Stable b) (hf : S.Finished b) :
    ¬ (∀ x, R x (S.input b) → A (S.source b) x) ∧
    ∃ U V, T (S.code (S.owner b)) (S.input b) empty U V ∧ H R (A (!S.source b)) U V := by
  obtain ⟨m, U, V, hm⟩ := hf
  obtain ⟨_, _, ht, _, ⟨x, hx, hr⟩, _⟩ := h.reserve b m U V hm
  exact ⟨fun hin => h.accounts.omitted hr (hin x hx), U, V, ht, h.preserve hs hm⟩

theorem no_finish (hb : S.born b) (hen : S.Enrolled (S.owner b)) (hs : S.Stable b)
    (hf : ¬ S.Finished b) :
    (∀ x, R x (S.input b) → A (S.source b) x) ∧
    ¬ ∃ U V, T (S.code (S.owner b)) (S.input b) empty U V ∧ H R (A (!S.source b)) U V := by
  constructor
  · intro x hx
    obtain ⟨ha, hrow⟩ := (h.row_iff x _).mp hx
    obtain ⟨hin, hne⟩ := h.address_ok x ha
    refine (h.accounts _ _).mpr ⟨hin, hne, ?_⟩
    intro t hr
    exact hf ⟨t, h.birth_action hb hr hrow⟩
  · rintro ⟨U, V, ht, horacle⟩
    obtain ⟨n, hn⟩ := h.negativeBound.late_pass h.accounts horacle
    obtain ⟨t, m, hcut, hslot⟩ := h.scheduled b hen U V ht (max b n)
    have hbt := le_trans (le_max_left b n) hcut
    have hnt := le_trans (le_max_right b n) hcut
    rcases h.attempt b t m U V hb hbt (fun s hbs _ => hs s hbs)
        (fun s _ W Z hg => hf ⟨s, W, Z, hg⟩) hslot ht (hn t hnt) with
        ⟨x, hx, hr⟩ | hm
    · exact h.accounts.omitted hr (horacle.1 x hx)
    · exact hf ⟨m, U, V, hm⟩

theorem disagreement : Disagreements R T empty qual A := by
  intro i e
  obtain ⟨a, hen, hi, he⟩ := h.enrolled_cover i e
  obtain ⟨b, ⟨hb, hba⟩, hperm⟩ := permanent_birth (h.recurrent a hen) (h.injury_bound a hen)
  subst a
  subst i
  subst e
  refine ⟨S.input b, h.row_qual _, ?_⟩
  intro heq
  by_cases hf : S.Finished b
  · obtain ⟨hfalse, htrue⟩ := h.finish hperm hf
    exact hfalse (heq.mpr htrue)
  · obtain ⟨htrue, hfalse⟩ := h.no_finish hb hen hperm hf
    exact hfalse (heq.mp htrue)

end Laws

end ShortData

def ShortRun (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (qual : α → Prop) (A : Bool → α → Prop) : Prop :=
  ∃ (κ : Type u) (_ : LinearOrder κ) (S : ShortData α κ), S.Laws R T empty qual A

theorem short_disagreement {R : α → α → Prop} {T : α → α → α → α → α → Prop}
    {empty : α} {qual : α → Prop} {A : Bool → α → Prop}
    (run : ShortRun R T empty qual A) : Disagreements R T empty qual A := by
  obtain ⟨κ, ord, S, h⟩ := run
  exact h.disagreement

end

end OrdinalRecursion.Priority
