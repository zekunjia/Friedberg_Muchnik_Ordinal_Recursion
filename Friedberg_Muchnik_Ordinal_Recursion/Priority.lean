module

public import Friedberg_Muchnik_Ordinal_Recursion.PriorityLong
public import Friedberg_Muchnik_Ordinal_Recursion.PriorityShort

namespace OrdinalRecursion.Priority

@[expose] public section

universe u

variable {α : Type u}

namespace LongData.Laws

variable {κ β γ : Type u} [LinearOrder κ] [LinearOrder β] [LinearOrder γ]
  {D : LongData α κ β γ} {R : α → α → Prop}
  {T : α → α → α → α → α → Prop} {empty : α} {qual : α → Prop}
  {A : Bool → α → Prop} {y : β} {b : γ} {r : κ}
  {c : Offer α κ β γ} {d : Event α κ β γ}

variable (h : D.Laws R T empty qual A)
include h

theorem target_time (hc : D.commit c) (hd : D.occurs d)
    (hs : d.side = (!D.src c)) (ht : c.stop ≤ d.time) :
    c.stop < d.time ∨ (D.marked ∧ c.stop = d.time) := by
  rcases lt_or_eq_of_le ht with hlt | he
  · exact Or.inl hlt
  · refine Or.inr ⟨?_, he⟩
    by_contra hn
    exact (Bool.not_eq_self _).mp (hs.symm.trans (h.common_side hn c hc d hd he))

theorem changing_subset (hn : ¬ D.marked) (hc : D.commit c)
    (ho : ¬ D.shut c.block) (hp : D.Permanent c.block c.label c.birth)
    (hd : D.occurs d) (he : d.block = c.block)
    (hs : d.side = (!D.src c)) (ht : c.stop < d.time) :
    ∀ x, d.region x → D.Tail c.block c.start x := by
  have hkind := h.changing_event hn d hd (he.symm ▸ ho)
  unfold ChangingEvent at hkind
  rw [he] at hkind
  have ha := (h.reserve_choice c hc).1
  have hnm := ha.2.1
  have hbefore := lt_of_le_of_lt (h.born_by c ha.1) hnm
  intro x hx
  rcases hkind with htail | ⟨s, hf, hside, hrow⟩
  · obtain ⟨a, t, hat, hxt⟩ := htail x hx
    exact ⟨a, t, lt_trans (lt_trans hnm ht) hat, hxt⟩
  · rcases lt_trichotomy d.origin c.label with hhi | heq | hlo
    · exact (hp.2 hn d.time (lt_trans hbefore ht) ⟨d.origin, hhi, s, hf⟩).elim
    · rw [heq] at hside
      exact ((Bool.not_eq_self _).mp (hs.symm.trans hside)).elim
    · have hms := h.erased_birth hn c.block c.label d.origin c.stop s d.time
        ⟨c.birth, h.chosen_bit c hc⟩ hlo ht hf
      exact ⟨d.origin, s, lt_trans hnm hms, hrow x hx⟩

theorem marked_small (hm : D.marked) (hc : D.commit c) (ho : ¬ D.shut c.block)
    (hex : D.Exact c.block c.label) (hd : D.occurs d) (he : d.block = c.block)
    (hs : d.side = (!D.src c)) (ht : c.stop ≤ d.time) :
    ¬ D.large d.side d.index c.pos d.region := by
  have hkind := h.marked_event hm d hd (he.symm ▸ ho)
  have hf : D.Bit d.block c.label c.stop := by
    rw [he]
    exact ⟨c.birth, h.chosen_bit c hc⟩
  rcases lt_trichotomy d.origin c.label with hhi | heq | hlo
  · have hr : D.Review c.block c.label c.stop d := Or.inr ⟨hm, he, hhi, ht⟩
    exact (h.reserve_choice c hc).2.2.2 d hr hs ((hex.1 c.stop d hr).mpr hd)
  · rcases hkind.2.2 with ⟨_, hside, _⟩ | ⟨hzero, _, _⟩
    · rw [he, heq] at hside
      exact ((Bool.not_eq_self _).mp (hs.symm.trans hside)).elim
    · rw [heq] at hzero
      exact (hzero c.stop ht hf).elim
  · have hagree : D.Agrees d.block c.label c.stop := by
      rw [he]
      exact hex.2 hm c.stop
    have hsub := hkind.subset_hit hlo ht hagree hf
    intro hlarge
    have hhit := h.mono d.side (D.index c.stop) d.index c.pos _ _ (h.size_le hd ht) hsub hlarge
    rw [he, hs] at hhit
    exact h.finish_test hm c hc hhit

theorem event_small (hc : D.commit c) (ho : ¬ D.shut c.block)
    (hex : D.Exact c.block c.label) (hp : D.Permanent c.block c.label c.birth)
    (hd : D.occurs d) (hs : d.side = (!D.src c)) (ht : c.stop ≤ d.time) :
    ¬ D.large d.side d.index c.pos d.region := by
  have he := h.reserve_choice c hc
  have htime := h.target_time hc hd hs ht
  have hnt := le_trans he.1.2.1.le ht
  rcases lt_trichotomy d.block c.block with hprev | heq | hnext
  · have hr : D.Review c.block c.label c.stop d := Or.inl ⟨hprev, htime⟩
    exact he.2.2.2 d hr hs ((hex.1 c.stop d hr).mpr hd)
  · by_cases hm : D.marked
    · exact h.marked_small hm hc ho hex hd heq hs ht
    · have hlt := htime.resolve_right (fun ht' => hm ht'.1)
      have hsub := h.changing_subset hm hc ho hp hd heq hs hlt
      intro hl
      have htail := h.mono d.side (D.index c.start) d.index c.pos _ _ (h.size_le hd hnt) hsub hl
      rw [hs] at htail
      exact he.2.1 (h.internal_rule hm c he.1 htail)
  · intro hl
    have hblock := h.mono d.side (D.index c.start) d.index c.pos _ _
      (h.size_le hd hnt) (h.in_block d hd) hl
    rw [hs] at hblock
    exact h.stopped_rule d c.stop hd htime (h.reserve_closes c hc d.block hnext hblock)

theorem preserve (hc : D.commit c) (ho : ¬ D.shut c.block)
    (hex : D.Exact c.block c.label) (hp : D.Permanent c.block c.label c.birth) :
    H R (A (!D.src c)) c.pos c.neg := by
  apply (h.reserve_choice c hc).2.2.1.preserve h.accounts
  intro t ht x hx hr
  obtain ⟨d, hd, hs, he, hresp⟩ := (h.event_ledger _ t x).mp hr
  have htime : c.stop ≤ d.time := he.symm ▸ ht
  have hsmall := h.event_small hc ho hex hp hd hs htime
  exact h.restraint c hc d hd hs htime hsmall x hx hresp

theorem finish (ho : ¬ D.shut y) (hex : D.Exact y b) (hp : D.Permanent y b r)
    (hf : ∃ m, D.finish y b r m) :
    ¬ (∀ x, R x (D.input y b r) → A (D.source y b) x) ∧
    ∃ U V, T (D.code y b) (D.input y b r) empty U V ∧ H R (A (!D.source y b)) U V := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, q, U, V, hc⟩ := h.chosen y b r m hm
  obtain ⟨d, hs, _, hr⟩ := h.default_request _ hc
  obtain ⟨x, hx, hneg⟩ := h.requested hr
  refine ⟨?_, U, V, (h.reserve_choice _ hc).1.2.2.1, h.preserve hc ho hex hp⟩
  intro hall
  rw [hs] at hneg
  exact hneg (hall x hx)

theorem marked_untouched {x : α} (hm : D.marked) (ho : ¬ D.shut y)
    (hex : D.Exact y b) (hn : ∀ m, ¬ D.finish y b r m)
    (hrow : D.row y b r x) (hd : D.occurs d) (he : d.block = y) (hx : d.region x) :
    False := by
  have hkind := h.marked_event hm d hd (he.symm ▸ ho)
  unfold MarkedEvent at hkind
  rw [he] at hkind
  rcases hkind.2.2 with ⟨hf, _, hsub⟩ | ⟨hzero, _, hhit⟩
  · obtain ⟨hb, hr⟩ := h.separate_rows _ _ _ _ _ _ hrow (hsub x hx)
    rw [← hb, ← hr] at hf
    exact hn d.time hf
  · obtain ⟨a, _, ha, _, hbit, _, hxa⟩ := hhit x hx
    obtain ⟨hba, _⟩ := h.separate_rows _ _ _ _ _ _ hrow hxa
    subst a
    exact hzero d.time le_rfl ((hex.2 hm d.time d.time d.origin le_rfl ha).mp hbit)

theorem changing_untouched {x : α} (hm : ¬ D.marked) (ho : ¬ D.shut y)
    (hn : ∀ m, ¬ D.finish y b r m) (hrow : D.row y b r x)
    (hd : D.occurs d) (he : d.block = y) (hx : d.region x) (ht : r ≤ d.time) :
    False := by
  have hkind := h.changing_event hm d hd (he.symm ▸ ho)
  unfold ChangingEvent at hkind
  rw [he] at hkind
  rcases hkind with htail | ⟨s, hf, _, hsub⟩
  · obtain ⟨a, s, hs, hxs⟩ := htail x hx
    obtain ⟨_, hrs⟩ := h.separate_rows _ _ _ _ _ _ hrow hxs
    exact (lt_of_le_of_lt ht hs).ne hrs
  · obtain ⟨hb, hr⟩ := h.separate_rows _ _ _ _ _ _ hrow (hsub x hx)
    rw [← hb, ← hr] at hf
    exact hn d.time hf

theorem input_positive (hv : D.valid y b) (ho : ¬ D.shut y)
    (hex : D.Exact y b) (hp : D.Permanent y b r) (hn : ∀ m, ¬ D.finish y b r m) :
    ∀ x, R x (D.input y b r) → A (D.source y b) x := by
  intro x hx
  obtain ⟨hin, hne, hrow⟩ := (h.input_ok y b r hv hp.1).2 x hx
  refine (h.accounts _ _).mpr ⟨hin, hne, ?_⟩
  intro t hr
  obtain ⟨d, hd, _, htime, hresponse⟩ := (h.event_ledger _ t x).mp hr
  have hreg := h.in_region d x hd hresponse
  have he := h.separate_blocks _ _ _ (h.in_block d hd x hreg) (h.row_in_block y b r x hrow)
  by_cases hm : D.marked
  · exact h.marked_untouched hm ho hex hn hrow hd he hreg
  · rcases lt_or_ge t r with htr | hrt
    · exact h.fresh_column hm y b r hp.1 x hx (Or.inr ⟨t, htr, hr⟩)
    · exact h.changing_untouched hm ho hn hrow hd he hreg (htime.symm ▸ hrt)

theorem no_finish (hv : D.valid y b) (hnamed : D.Named y b) (ho : ¬ D.shut y) (hex : D.Exact y b)
    (hp : D.Permanent y b r) (hn : ∀ m, ¬ D.finish y b r m) :
    (∀ x, R x (D.input y b r) → A (D.source y b) x) ∧
    ¬ ∃ U V, T (D.code y b) (D.input y b r) empty U V ∧ H R (A (!D.source y b)) U V := by
  refine ⟨h.input_positive hv ho hex hp hn, ?_⟩
  rintro ⟨U, V, ht, horacle⟩
  have hb := h.display.negativeBound h.accounts h.positions h.clock_laws.well_order
  obtain ⟨cut, hcut⟩ := hb.late_pass h.accounts horacle
  obtain ⟨n, m, q, hcn, hnm, hslot⟩ := h.schedule hv ho hp hnamed hn U V ht (max cut r)
  let c : Offer α κ β γ := ⟨y, b, r, n, m, q, U, V⟩
  have hle := le_trans (le_max_left cut r) hcn
  have hrm := lt_of_le_of_lt (le_trans (le_max_right cut r) hcn) hnm
  have hc : D.Candidate R T empty c := ⟨hslot, hnm, ht, hcut n hle⟩
  have he := h.eligible hc hex (hcut m (le_trans hle hnm.le)) horacle.1
  by_cases hm : D.marked
  · rcases h.marked_decision hm c he (h.remains_open y b hv ho m) (hex.2 hm m) with hf | hhit
    · exact hn m hf
    · obtain ⟨d, hs, _, hreq⟩ := h.hit_request c hhit
      obtain ⟨x, hx, hneg⟩ := h.requested hreq
      rw [hs] at hneg
      exact hneg (horacle.1 x hx)
  · rcases h.changing_decision hm c he (h.remains_open y b hv ho m) with hf | hinj
    · exact hn m hf
    · exact hp.2 hm m hrm hinj

theorem disagreement : Disagreements R T empty qual A := by
  intro i e
  obtain ⟨y, b, hcut, hv, hi, he, hnamed, hex⟩ := h.predicted i e
  have ho := h.open_block hcut
  obtain ⟨r, hp⟩ := h.permanent hv ho
  subst i
  subst e
  refine ⟨D.input y b r, (h.input_ok y b r hv hp.1).1, ?_⟩
  intro heq
  by_cases hf : ∃ m, D.finish y b r m
  · obtain ⟨hfalse, htrue⟩ := h.finish ho hex hp hf
    exact hfalse (heq.mpr htrue)
  · obtain ⟨htrue, hfalse⟩ := h.no_finish hv hnamed ho hex hp (fun m hm => hf ⟨m, hm⟩)
    exact hfalse (heq.mp htrue)

end LongData.Laws

def LongRun (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (qual : α → Prop) (A : Bool → α → Prop) : Prop :=
  ∃ (κ β γ : Type u) (_ : LinearOrder κ) (_ : LinearOrder β) (_ : LinearOrder γ)
    (D : LongData α κ β γ), D.Laws R T empty qual A

theorem long_disagreement {R : α → α → Prop} {T : α → α → α → α → α → Prop}
    {empty : α} {qual : α → Prop} {A : Bool → α → Prop}
    (run : LongRun R T empty qual A) : Disagreements R T empty qual A := by
  obtain ⟨κ, β, γ, ok, ob, og, D, h⟩ := run
  exact h.disagreement

end

end OrdinalRecursion.Priority
