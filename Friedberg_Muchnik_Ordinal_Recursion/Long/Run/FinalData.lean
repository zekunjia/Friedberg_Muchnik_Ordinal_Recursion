module

public import Friedberg_Muchnik_Ordinal_Recursion.Endpoints
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalBirth

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

def Response (R : Run t d) (f : EventView β ρ) (x : Obj β) : Prop :=
  ∃ e, t.event e = f ∧ R.Actual e ∧ R.respond e x

def Request (R : Run t d) (f : EventView β ρ) (U : Obj β) : Prop :=
  ∃ x, R.Response f x ∧ Mem x U

noncomputable def data (R : Run t d) : Data β ρ where
  ledger := R.ledger
  clock := stageClock h l
  sideIndex := sideIndex h
  index := R.index
  ready := t.Ready d
  shown n q U V w := d.Shown n q (Eval.triple U V w)
  matrix := R.mat
  earlier := Mem
  marked := t.AboveKappa
  base := start h
  blockSet y x := Mem x (block h l (blockObj h y))
  row y b r x := Mem x (row h l (blockObj h y) (t.labelObj b) (obj h r))
  input := R.input
  valid := t.Valid
  source := t.source
  code := t.code d
  born := R.Born
  finish := R.Finish
  bit y b n a := Mem (t.bitCode n a) (t.inner y b)
  report := t.Report
  occurs := t.Occurs R.Actual
  response := R.Response
  request := R.Request
  large := R.Large
  offer := R.Offers
  assigned := R.Assigned
  toHit := R.ToHit
  sent := R.Sent
  commit := R.Commit
  openAt := R.OpenAt
  shut := R.Shut
  stopped := R.Stopped

theorem candidate_iff (u : R.Metadata) :
    R.data.Candidate Mem (codedTable h) (ops h).empty c ↔ R.Candidate c := by
  refine ⟨fun p => ⟨p.1, p.2.2.2⟩, fun p => ⟨p.1, p.slot.lt, ?_, p.2⟩⟩
  obtain ⟨w, _, e⟩ := p.1.2.2.2.2.2.2.2
  exact (u.evaluator _ _ _ _).mpr ⟨w, e⟩

theorem eligible_iff (u : R.Metadata) :
    R.data.Eligible Mem (codedTable h) (ops h).empty c ↔ R.Eligible c :=
  and_congr (candidate_iff u) Iff.rfl

theorem offer (k : R.Dynamics) (v : t.Valid y b) (p : R.Born y b r)
    (g : R.OpenAt y n) (rn : r ≤ n)
    (f : ¬t.AboveKappa → R.Survives y b r n) (z : ∀ j, j < n → ¬R.Finish y b r j)
    (s : Slots h l (t.source y b) n m) (l' : t.Ready d y b n) {U V w : Obj β}
    (p' : d.Shown n q (Eval.triple U V w))
    (a : R.mat (t.code d y b) (R.input y b r) U V w) :
    R.Offers ⟨y, b, r, n, m, q, U, V⟩ := by
  have j := k.visit _ _ _ _ v g.2.1 s l'.1
  exact ⟨v, j, p.current k j rn f, rn, z, s, l', w, p', a⟩

theorem Paid.request {i : Bool} {U : Obj β} (p : R.Paid i n U) :
    ∃ f : EventView β ρ, f.side = i ∧ f.time = n ∧ R.Request f U := by
  obtain ⟨e, v, m, z, x, c, r⟩ := p
  exact ⟨t.event e, m, z, x, ⟨e, rfl, v, c⟩, r⟩

theorem received {f : EventView β ρ} {U : Obj β} (p : R.Request f U) :
    R.data.occurs f ∧ ∃ x, R.data.response f x ∧ Mem x U := by
  obtain ⟨x, ⟨e, r, a, y⟩, m⟩ := p
  exact ⟨⟨e, r, a⟩, x, ⟨e, r, a, y⟩, m⟩

theorem Payments.event_iff (a : R.Payments A) (i : Bool) (n : StrictCofinalityIndex β) (x : Obj β) :
    R.ledger.response i n x ↔
      ∃ f, R.data.occurs f ∧ f.side = i ∧ f.time = n ∧ R.data.response f x := by
  rw [a.event_ledger]
  constructor
  · rintro ⟨e, v, s, m, r⟩
    exact ⟨t.event e, ⟨e, rfl, v⟩, s, m, e, rfl, v, r⟩
  · rintro ⟨_, _, s, m, e, rfl, v, r⟩
    exact ⟨e, v, s, m, r⟩

theorem Payments.normalized (a : R.Payments A) : Normalized h A := by
  intro i
  refine ⟨a.native i, fun x m => (a.inside x).mp ((a.accounts i x).mp m).1, ?_, ?_⟩
  · refine (a.accounts _ _).mpr ⟨(a.inside _).mpr ((cut_point h _).mpr (projectum_limit h).pos),
      by rw [a.one]; exact zero_ne_one h, ?_⟩
    intro n g
    obtain ⟨e, v, _, _, r⟩ := (a.event_ledger _ _ _).mp g
    exact Addresses.no_zero h l le_rfl (t.region_domain (a.in_region e v _ r))
  · exact fun p => ((a.accounts i _).mp p).2.1 a.one.symm

theorem Payments.weaken (a : R.Payments A) (i : Bool) (n m : StrictCofinalityIndex β) (U : Obj β)
    (W Z : Obj β → Prop) (le : n ≤ m) (sub : ∀ x, W x → Z x) :
    R.Large i m U W → R.Large i n U Z := by
  rintro ⟨V, f, p⟩
  exact ⟨V, fun x t => ⟨(f x t).1, sub x (f x t).2⟩,
    large_mono h l a.live a.scale le (fun _ => id) p⟩

theorem Payments.protect (a : R.Payments A) (p : R.Commit c) {f : EventView β ρ}
    (s : f.side = (!t.source c.block c.label)) (u : c.stop ≤ f.time)
    (z : ¬ R.Large f.side f.index c.pos f.region) (x : Obj β) (m : Mem x c.pos) :
    ¬ R.Response f x := by
  rintro ⟨e, rfl, v, r⟩
  exact a.restraint c p e v s u (fun g => z (a.large.mpr g)) _ m r

theorem Payments.archived (a : R.Payments A) (p : R.Candidate c) {f : EventView β ρ}
    (v : R.data.occurs f) (s : f.side = (!t.source c.block c.label)) (u : c.start < f.time)
    (z : R.Large f.side f.index c.pos f.region) : R.Request f c.pos := by
  obtain ⟨e, rfl, g⟩ := v
  obtain ⟨x, r, m⟩ := a.archive_request c p e g s u (a.large.mp z)
  exact ⟨x, ⟨e, rfl, g, r⟩, m⟩

end Run
end
end OrdinalRecursion.Long
