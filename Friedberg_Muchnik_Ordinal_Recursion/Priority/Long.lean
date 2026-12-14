module

public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Events

namespace OrdinalRecursion.Priority.LongData

@[expose] public section

universe u

variable {α κ β γ : Type u}
  [LinearOrder κ] [LinearOrder β] [LinearOrder γ] (D : LongData α κ β γ)

structure Laws (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (qual : α → Prop) (A : Bool → α → Prop) : Prop where
  label_order : WellFounded ((· < ·) : γ → γ → Prop)
  clock_laws : D.clock.Laws
  positions : WellFounded D.earlier
  accounts : D.ledger.Accounts A
  display : D.ledger.DisplayRule R D.earlier
  predicted : ∀ i e, ∃ y b, D.ClosedCut y ∧ D.valid y b ∧ D.source y b = i ∧
    D.code y b = e ∧ D.Named y b ∧ D.Exact y b
  row_in_block : ∀ y b r x, D.row y b r x → D.blockSet y x
  separate_blocks : ∀ y z x, D.blockSet y x → D.blockSet z x → y = z
  separate_rows : ∀ y b a r s x, D.row y b r x → D.row y a s x → b = a ∧ r = s
  input_ok : ∀ y b r, D.valid y b → D.born y b r → qual (D.input y b r) ∧
    ∀ x, R x (D.input y b r) → D.ledger.inside x ∧ x ≠ D.ledger.one ∧ D.row y b r x
  marked_birth : D.marked → ∀ y b, D.valid y b → D.born y b D.base
  fresh_column : ¬ D.marked → ∀ y b r, D.born y b r → ∀ x, R x (D.input y b r) →
    ¬ D.ledger.Prior (D.source y b) r x
  remains_open : ∀ y b, D.valid y b → ¬ D.shut y → ∀ t, D.openAt y t
  inspection : ¬ D.marked → ∀ y b, D.valid y b → ∀ n m, D.openAt y n →
    D.clock.Slots (D.sideIndex (D.source y b)) n m →
    ∃ r, r ≤ n ∧ D.born y b r ∧ ∀ t, r < t → t < n → ¬ D.Injury y b t
  erase : ¬ D.marked → ∀ y b m n, m < n → D.Bit y b m → D.Bit y b n →
    ∃ a t, a < b ∧ m < t ∧ t < n ∧ D.Bit y a t
  collect : ¬ D.marked → ∀ y b, (∀ a, a < b → ∃ n, ∀ t, n ≤ t → ¬ D.Bit y a t) →
    ∃ n, ∀ a, a < b → ∀ t, n ≤ t → ¬ D.Bit y a t
  erased_birth : ¬ D.marked → ∀ y b a m r t, D.Bit y b m → b < a → m < t →
    D.finish y a r t → m < r
  born_by : ∀ c, D.offer c → c.birth ≤ c.start
  evaluator : ∀ e P U V, T e P empty U V ↔ ∃ w, D.matrix e P U V w
  display_triples : ∀ U V w, ∃ q n, ∀ t, n ≤ t → D.shown t q U V w
  visit : ∀ y b r, D.valid y b → D.born y b r → ∀ n m q U V w, D.openAt y n → r ≤ n →
    (¬ D.marked → ∀ t, r < t → t < n → ¬ D.Injury y b t) →
    (∀ t, t < n → ¬ D.finish y b r t) →
    D.clock.Slots (D.sideIndex (D.source y b)) n m → D.ready y b n →
    D.shown n q U V w → D.matrix (D.code y b) (D.input y b r) U V w →
    D.offer ⟨y, b, r, n, m, q, U, V⟩
  size_mono : ∀ n t, n ≤ t → D.index n ≤ D.index t
  actual_size : ∀ d, D.occurs d → d.index = D.index d.time
  event_ledger : ∀ i t x, D.ledger.response i t x ↔
    ∃ d, D.occurs d ∧ d.side = i ∧ d.time = t ∧ D.response d x
  in_region : ∀ d x, D.occurs d → D.response d x → d.region x
  in_block : ∀ d, D.occurs d → ∀ x, d.region x → D.blockSet d.block x
  marked_event : D.marked → ∀ d, D.occurs d → ¬ D.shut d.block → D.MarkedEvent d
  changing_event : ¬ D.marked → ∀ d, D.occurs d → ¬ D.shut d.block → D.ChangingEvent d
  mono : ∀ i n t U W Z, n ≤ t → (∀ x, W x → Z x) →
    D.large i t U W → D.large i n U Z
  received : ∀ d U, D.request d U → D.occurs d ∧ ∃ x, D.response d x ∧ R x U
  restraint : ∀ c, D.commit c → ∀ d, D.occurs d → d.side = (!D.src c) →
    c.stop ≤ d.time → ¬ D.large d.side d.index c.pos d.region →
    ∀ x, R x c.pos → ¬ D.response d x
  closing : ∀ y, D.shut y → (∃ c, D.sent c y) ∨
    ∃ c, D.commit c ∧ c.block < y ∧ D.openAt y c.start ∧
      D.large (!D.src c) (D.index c.start) c.pos (D.blockSet y)
  destination : ∀ c y, D.sent c y → c.block < y ∧ c.q < y
  terminal_rule : ∀ c, D.Candidate R T empty c → ∀ y, c.block < y → c.q < y →
    D.openAt y c.start → D.large (!D.src c) (D.index c.start) c.pos (D.blockSet y) →
      D.assigned c
  internal_rule : ¬ D.marked → ∀ c, D.Candidate R T empty c →
    D.large (!D.src c) (D.index c.start) c.pos (D.Tail c.block c.start) → D.assigned c
  reserve_choice : ∀ c, D.commit c → D.Eligible R T empty c
  chosen : ∀ y b r m, D.finish y b r m →
    ∃ n q U V, D.commit ⟨y, b, r, n, m, q, U, V⟩
  chosen_bit : ∀ c, D.commit c → D.finish c.block c.label c.birth c.stop
  reserve_closes : ∀ c, D.commit c → ∀ y, c.block < y →
    D.large (!D.src c) (D.index c.start) c.pos (D.blockSet y) → D.stopped y c.stop
  stopped_rule : ∀ d m, D.occurs d → (m < d.time ∨ (D.marked ∧ m = d.time)) →
    ¬ D.stopped d.block m
  common_side : ¬ D.marked → ∀ c, D.commit c → ∀ d, D.occurs d →
    c.stop = d.time → d.side = D.src c
  finish_test : D.marked → ∀ c, D.commit c →
    ¬ D.large (!D.src c) (D.index c.stop) c.pos (D.Hit c.block c.label c.stop (!D.src c))
  marked_decision : D.marked → ∀ c, D.Eligible R T empty c → D.openAt c.block c.stop →
    D.Agrees c.block c.label c.stop →
    D.finish c.block c.label c.birth c.stop ∨ D.toHit c
  changing_decision : ¬ D.marked → ∀ c, D.Eligible R T empty c → D.openAt c.block c.stop →
    D.finish c.block c.label c.birth c.stop ∨ D.Injury c.block c.label c.stop
  default_request : ∀ c, D.commit c →
    ∃ d, d.side = D.src c ∧ d.time = c.stop ∧ D.request d (D.test c)
  archive_request : ∀ c, D.Candidate R T empty c → ∀ d, D.occurs d →
    d.side = (!D.src c) → c.start < d.time → D.large d.side d.index c.pos d.region →
    D.request d c.pos
  primary_request : ∀ c, D.Candidate R T empty c → D.assigned c →
    ∃ d, d.side = (!D.src c) ∧ d.time = c.start ∧ D.request d c.pos
  hit_request : ∀ c, D.toHit c →
    ∃ d, d.side = (!D.src c) ∧ d.time = c.stop ∧ D.request d c.pos

variable {D} {R : α → α → Prop} {T : α → α → α → α → α → Prop}
  {empty : α} {qual : α → Prop} {A : Bool → α → Prop}
  {y : β} {b : γ} {r : κ} {c : Offer α κ β γ} {d : Event α κ β γ}

namespace Laws

variable (h : D.Laws R T empty qual A)
include h

theorem open_block (hcut : D.ClosedCut y) : ¬ D.shut y := by
  intro hshut
  rcases h.closing y hshut with ⟨c, hs⟩ | ⟨c, hc, hcy, hopen, hlarge⟩
  · obtain ⟨hcy, hq⟩ := h.destination c y hs
    exact (lt_irrefl y) (hcut.1 c y hs hcy hq)
  · have he := h.reserve_choice c hc
    exact he.2.1 (h.terminal_rule c he.1 y hcy (hcut.2 c hc hcy) hopen hlarge)

theorem recurrent (hm : ¬ D.marked) (y : β) (b : γ) (hv : D.valid y b)
    (ho : ¬ D.shut y) : Recurrent (D.born y b) (D.Injury y b) := by
  intro cut
  obtain ⟨n, m, hcut, hslot⟩ := h.clock_laws.recur (D.sideIndex (D.source y b)) cut
  exact ⟨n, hcut, h.inspection hm y b hv n m (h.remains_open y b hv ho n) hslot⟩

theorem permanent (hv : D.valid y b) (ho : ¬ D.shut y) :
    ∃ r, D.Permanent y b r := by
  by_cases hm : D.marked
  · exact ⟨D.base, h.marked_birth hm y b hv, fun hn => (hn hm).elim⟩
  obtain ⟨n, hn⟩ := bounded_injuries h.label_order h.clock_laws.later (D.Bit y)
    (h.erase hm y) (h.collect hm y) b
  have bound : ∃ n, ∀ t, n ≤ t → ¬ D.Injury y b t := by
    refine ⟨n, ?_⟩
    rintro t hnt ⟨a, ha, hf⟩
    exact hn a ha t hnt hf
  obtain ⟨r, hr, hs⟩ := permanent_birth (h.recurrent hm y b hv ho) bound
  exact ⟨r, hr, fun _ => hs⟩

theorem schedule (hv : D.valid y b) (ho : ¬ D.shut y) (hp : D.Permanent y b r)
    (hnamed : D.Named y b) (hn : ∀ m, ¬ D.finish y b r m)
    (U V : α) (ht : T (D.code y b) (D.input y b r) empty U V) (cut : κ) :
    ∃ n m q, cut ≤ n ∧ n < m ∧ D.offer ⟨y, b, r, n, m, q, U, V⟩ := by
  obtain ⟨a, ha⟩ := hnamed
  obtain ⟨w, hw⟩ := (h.evaluator _ _ _ _).mp ht
  obtain ⟨q, s, hs⟩ := h.display_triples U V w
  obtain ⟨n, m, hlate, hslot⟩ := h.clock_laws.recur (D.sideIndex (D.source y b))
    (max (max cut r) (max a s))
  obtain ⟨hcut, hr⟩ := max_le_iff.mp (le_trans (le_max_left _ _) hlate)
  obtain ⟨han, hsn⟩ := max_le_iff.mp (le_trans (le_max_right _ _) hlate)
  exact ⟨n, m, q, hcut, (hslot.consecutive h.clock_laws).1,
    h.visit y b r hv hp.1 n m q U V w (h.remains_open y b hv ho n) hr
      (fun hm t hrt _ => hp.2 hm t hrt) (fun t _ => hn t) hslot
      (ha n han) (hs n hsn) hw⟩

theorem size_le {n : κ} (hd : D.occurs d) (ht : n ≤ d.time) : D.index n ≤ d.index := by
  rw [h.actual_size d hd]
  exact h.size_mono _ _ ht

theorem requested {U : α} (hr : D.request d U) :
    ∃ x, R x U ∧ ¬ A d.side x := by
  obtain ⟨hd, x, hx, hu⟩ := h.received d U hr
  have he := (h.event_ledger d.side d.time x).mpr ⟨d, hd, rfl, rfl, hx⟩
  exact ⟨x, hu, h.accounts.omitted he⟩

theorem eligible (hc : D.Candidate R T empty c)
    (hex : D.Exact c.block c.label)
    (hp : D.ledger.Pass R (!D.src c) c.stop c.pos c.neg)
    (hu : ∀ x, R x c.pos → A (!D.src c) x) :
    D.Eligible R T empty c := by
  refine ⟨hc, ?_, hp, ?_⟩
  · intro ha
    obtain ⟨d, hs, _, hr⟩ := h.primary_request c hc ha
    obtain ⟨x, hx, hn⟩ := h.requested hr
    exact hn (hs.symm ▸ hu x hx)
  · intro d hreview hs hreport hl
    have hd := (hex.1 c.stop d hreview).mp hreport
    have hle : c.stop ≤ d.time := by
      rcases hreview with ⟨_, ht | ⟨_, ht⟩⟩ | ⟨_, _, _, ht⟩
      · exact ht.le
      · exact ht.le
      · exact ht
    obtain ⟨x, hx, hn⟩ := h.requested
      (h.archive_request c hc d hd hs (lt_of_lt_of_le hc.2.1 hle) hl)
    exact hn (hs.symm ▸ hu x hx)

end Laws

end

end OrdinalRecursion.Priority.LongData
