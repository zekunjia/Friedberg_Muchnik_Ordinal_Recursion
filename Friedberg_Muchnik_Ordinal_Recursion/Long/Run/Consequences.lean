module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalEvents
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalPrediction
public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Disagreement

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Laws

theorem priority (w : Laws R A) :
    R.data.Laws Mem (codedTable h) (ops h).empty (FullSupport (projectum β)) A where
  label_order := wellFounded_lt
  clock_laws := clock_laws (kappa_limit h) (kappa_closed h l)
  positions := InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf
  accounts := w.accounts
  display := w.display
  predicted := Run.predicted w.toMetadata w.toDynamics
  row_in_block := fun _ _ _ _ => Run.row_in_block
  separate_blocks := fun _ _ _ => Run.separate_blocks
  separate_rows := fun _ _ _ _ _ _ => Run.separate_rows
  input_ok := by
    intro y b r _ _
    refine ⟨Run.input_full w.toDynamics y b r, ?_⟩
    intro x hx
    have z := Run.input_row w.toDynamics hx
    have g := ((mem_row h l).mp z).domain
    refine ⟨(w.inside _).mpr (Addresses.within h l le_rfl g), ?_, z⟩
    change x ≠ R.ledger.one
    rw [w.one]
    exact fun e => Addresses.no_one h l le_rfl (e ▸ g)
  marked_birth := fun j _ _ _ => .inl ⟨j, rfl⟩
  fresh_column := by
    intro j y b r v
    exact w.fresh j y b r ((v.resolve_left fun p => j p.1).2.1)
  remains_open := fun _ _ => Run.remains_open w.toMetadata
  inspection := fun j _ _ v _ _ => Run.inspection w.toMetadata w.toDynamics j v
  erase := fun j _ _ _ _ => Run.erase w.toMetadata w.toDynamics j
  collect := Run.collect w.toMetadata w.toDynamics
  erased_birth := fun j _ _ _ _ _ _ => Run.erased_birth w.toMetadata w.toDynamics j
  born_by := fun _ v => v.2.2.2.1
  evaluator := w.evaluator
  display_triples := fun U V p => d.displays_all (Eval.triple U V p)
  visit := fun _ _ _ v p _ _ _ _ _ _ o rn f z s g x =>
    Run.offer w.toDynamics v p o rn f z s g x
  size_mono := fun _ _ m => w.index_mono m
  actual_size := by
    rintro _ ⟨_, rfl, v⟩
    exact v.size
  event_ledger := w.toPayments.event_iff
  in_region := by
    rintro _ _ _ ⟨e, rfl, v, g⟩
    exact w.in_region e v _ g
  in_block := by
    rintro _ ⟨e, rfl, v⟩ _
    exact (v.description w.toMetadata w.toDynamics).in_block
  marked_event := by
    rintro j _ ⟨e, rfl, v⟩
    exact (v.description w.toMetadata w.toDynamics).marked w.toMetadata w.toDynamics j
  changing_event := by
    rintro j _ ⟨e, rfl, v⟩
    exact (v.description w.toMetadata w.toDynamics).changing w.toMetadata w.toDynamics j
  mono := w.toPayments.weaken
  received := fun _ _ => Run.received
  restraint := fun _ p _ _ => w.toPayments.protect p
  closing := fun _ => Run.closing w.toMetadata w.toDynamics w.toPayments
  destination := fun _ _ => Run.Sent.destination
  terminal_rule := fun _ p _ => ((Run.candidate_iff w.toMetadata).mp p).terminal
    w.toMetadata w.toDynamics w.toPayments
  internal_rule := fun j _ p => ((Run.candidate_iff w.toMetadata).mp p).internal
    w.toMetadata w.toDynamics w.toPayments j
  reserve_choice := fun _ v => (Run.eligible_iff w.toMetadata).mpr
    (Run.Commit.eligible v w.toMetadata w.toDynamics)
  chosen := fun _ _ _ _ g => Run.Finish.commit g w.toMetadata w.toDynamics
  chosen_bit := fun _ g => Run.Commit.finish g w.toDynamics
  reserve_closes := fun _ v _ => Run.Commit.closes v w.toMetadata w.toPayments
  stopped_rule := by
    rintro _ _ ⟨_, rfl, v⟩
    exact (v.description w.toMetadata w.toDynamics).not_stopped w.toMetadata w.toDynamics
  common_side := by
    rintro j _ p _ ⟨_, rfl, v⟩
    exact (v.description w.toMetadata w.toDynamics).common_side w.toMetadata j p
  finish_test := fun j _ => Run.Commit.hit_small w.toMetadata w.toPayments j
  marked_decision := fun j _ p => Run.marked_action w.toMetadata w.toDynamics j
    ((Run.eligible_iff w.toMetadata).mp p)
  changing_decision := fun j _ p => Run.changing_action w.toMetadata w.toDynamics j
    ((Run.eligible_iff w.toMetadata).mp p)
  default_request := fun c p => (w.default_request c p).request
  archive_request := fun _ p _ => w.toPayments.archived ((Run.candidate_iff w.toMetadata).mp p)
  primary_request := fun c p a =>
    (w.primary_request c ((Run.candidate_iff w.toMetadata).mp p) a).request
  hit_request := fun c p => (w.hit_request c p).request

theorem result (w : Laws R A) : DisagreementAt h (codedTable h) :=
  ⟨A, w.toPayments.normalized, w.priority.disagreement⟩

end Laws
end
end OrdinalRecursion.Long
