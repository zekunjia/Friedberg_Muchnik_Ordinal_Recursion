module

public import Friedberg_Muchnik_Ordinal_Recursion.Endpoints
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Run.FinalVisit

@[expose] public section

namespace OrdinalRecursion.Short.Run.Local

open Order Ordinal Schedule Priority Addresses

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {B : Base h l}
  {R : Run β} {A : Bool → Obj β → Prop}

theorem normalized (a : Local B R A) : Normalized h A := by
  intro i
  refine ⟨a.native i, fun x hx => (a.inside x).mp ((a.accounts i x).mp hx).1, ?_, ?_⟩
  · apply (a.accounts _ _).mpr
    refine ⟨(a.inside _).mpr ((cut_point h _).mpr (projectum_limit h).pos), ?_, ?_⟩
    · rw [a.one]
      exact zero_ne_one h
    · intro t m
      exact no_zero h l (kappa_spec h).1 (a.located _ _ _ m)
  · exact fun hit => ((a.accounts i _).mp hit).2.1 a.one.symm

theorem laws (a : Local B R A) :
    (R.data B).Laws Mem (codedTable h) (ops h).empty (FullSupport (projectum β)) A where
  accounts := a.accounts
  row_iff := B.row_mem
  address_ok := by
    intro x hx
    have hk := (kappa_spec h).1
    refine ⟨(a.inside x).mpr (within h l hk hx), ?_⟩
    change x ≠ R.ledger.one
    rw [a.one]
    exact fun eq => no_one h l hk (eq ▸ hx)
  row_qual := B.full
  representatives := representatives h l
  exclusions := by
    intro C sub inj
    obtain ⟨t, et⟩ := Catalog.onto h B.cat C
    exact ⟨t, a.exclusions C (thin_of_rows l sub inj) t et⟩
  enrolled_cover := B.cover
  clock_laws := clock_laws (kappa_limit h) (kappa_closed h l)
  decode_onto := B.decode_onto
  evaluator := B.correct
  inspection := fun _ _ _ _ => a.inspection
  label_code := fun _ _ => (pair_split (t := kappa_limit h) (cl := kappa_closed h l) _).symm
  collection := a.collection
  erasure := by
    intro b c s t U V W Z f g eq lt
    change R.finish (B.owner b) b s U V at f
    change R.finish (B.owner c) c t W Z at g
    change B.owner b = B.owner c at eq
    rw [← eq] at g
    obtain ⟨v, sv, vt, inj⟩ := a.erased f g lt
    exact ⟨v, sv, vt, a.injury_iff.mpr inj⟩
  birth_visit := fun b e => ⟨B.owner b, e.2.1⟩
  marker_rule := by
    intro t pt s st
    obtain ⟨less, bound⟩ := a.marked t pt s st
    exact ⟨less, fun i x hx => bound _ _ hx _ ((B.row_mem _ _).mpr
      ⟨a.located i s x hx, rfl⟩)⟩
  located := a.located
  action_kind := by
    intro i t x m
    by_cases pt : B.Primary t
    · exact .inl pt
    obtain ⟨v, b, U, V, f, e, row⟩ := a.other t pt i x m
    obtain rfl := (a.born_of_finish f).2.1
    exact .inr ⟨b, U, V, f, e, ((B.row_mem _ _).mp row).2⟩
  primary_region := by
    intro i t x pt m
    obtain ⟨r, e, tr⟩ := a.primary t pt i x m
    exact ⟨pt, tr.trans_eq ((B.row_mem _ _).mp e).2.symm⟩
  attempt := fun _ _ _ _ _ birth bt live free slot _ pass =>
    a.try_slot birth bt live free slot pass
  reserve_action := fun _ _ _ _ => a.reserved
  surviving := fun _ _ _ _ f s bs sm inj =>
    (a.born_of_finish f).2.2.2 s bs sm (a.injury_iff.mp inj)
  primary_protect := fun _ _ _ _ f _ mt _ pt _ hx => a.protect_primary f mt pt hx
  reserve_protect := fun _ _ _ _ f _ _ _ _ g mt _ gt _ hx => a.protect_reserve f g mt gt hx

theorem result (a : Local B R A) : DisagreementAt h (codedTable h) :=
  ⟨A, a.normalized, a.laws.disagreement⟩

end OrdinalRecursion.Short.Run.Local

end
