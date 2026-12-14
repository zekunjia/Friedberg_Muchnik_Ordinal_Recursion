module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Expired
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Fresh

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

namespace Construction

variable (s : Construction β)

variable {e T w U V : Obj β}

def Opportunity (i : Bool) (T e x : Obj β) : Prop :=
  ∃ U V w, OrdinalRecursion.H Mem (s.Oracle (!i)) U V ∧
    ((T = HighOrdinal.zero ∧ s.matrix ![e, x, U, V, w]) ∨
      (T ≠ HighOrdinal.zero ∧ Mem x e ∧ V = HighOrdinal.zero)) ∧
    ∃ j < projectum β, ∀ y, Mem y V → Cut (projectum β) y → Cut j y

theorem identifies {s : Construction β} (g : s.Acts n d) (eq : High.field 0 d = k)
    (h : ProgramCheck k (Eval.triple (tag i) T e) w) :
    side d = i ∧ task d = T ∧ High.field 1 d = e := by
  have u := g.ok.1.named
  rw [eq] at u
  obtain ⟨v, f⟩ := Eval.pair_eq.mp
    (program_spec.2.single _ _ _ u ((program_iff _ _).mpr ⟨w, h⟩))
  refine ⟨?_, Eval.pair_eq.mp f⟩
  rw [side, v]
  cases i <;> simp [tag_zero]

theorem no_opportunity (h : ProgramCheck (number n) (Eval.triple (tag i) T e) w)
    (l : s.Lost (number n)) :
    ∃ b < projectum β, ∀ x, Cut (projectum β) x → ¬ Cut b x → ¬ s.Oracle i x →
      ¬ s.Opportunity i T e x := by
  have hk := program_spec.2.domain _ _ ((program_iff _ _).mpr ⟨w, h⟩)
  obtain ⟨j, hj, g⟩ := s.free_interval hk
  refine ⟨j, hj, ?_⟩
  rintro x hx fresh absent ⟨U, V, p, ⟨u, v⟩, computation, b, hb, m⟩
  obtain ⟨a, z, ha, sp, prior⟩ := g x hx fresh
  obtain ⟨c, hc, cx⟩ := mem_toZFSet_iff.mp hx
  have hC := max_lt ((projectum_limit limit).succ_lt hc) hb
  let C := point limit (hC.trans s.projectum_lt)
  have xC : Mem x C := mem_toZFSet_iff.mpr
    ⟨c, (lt_succ c).trans_le (le_max_left _ _), cx⟩
  have vC : ∀ y, Mem y V → Cut (projectum β) y → Mem y C :=
    fun y hy t => toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _) (m y hy t)
  let r := ticket n i e x U V p w a T C z
  obtain ⟨kr, er, ir, _, ur, vr, pr, wr, ar, tr, cr, zr, sr⟩ :=
    ticket_fields n i e x U V p w a T C z
  have xr : High.field 3 r = x := by simp only [r, ticket, field, snd_pair, fst_pair]
  have recd : Record r := by
    dsimp only [Record, r]
    rwa [kr, sr, tr, er, wr]
  have small : Small r := by
    unfold Small
    rw [xr]
    dsimp only [r]
    rw [cr, vr]
    exact ⟨(cut_point limit _).mpr hC, xC, vC⟩
  have mark : Tag r := by
    unfold Tag
    rw [xr]
    dsimp only [r]
    rw [ar, kr, zr]
    exact ⟨ha, sp⟩
  obtain ⟨N, past⟩ := s.expired hk l
  obtain ⟨J, sup⟩ := s.settles (!i) U u
  apply s.never r recd.small (max N J)
  intro t ht
  obtain ⟨hN, hJ⟩ := max_le_iff.mp ht
  refine ⟨recd, small, mark, ?_, ?_⟩
  · unfold Free Clear Respects Higher
    rw [xr]
    dsimp only [r]
    rw [ir, vr]
    refine ⟨fun ent => absent (s.earlier ent), fun y hy ent => v _ hy (s.earlier ent), ?_⟩
    intro q hq d hd
    obtain ⟨m, _, f⟩ := s.at_iff.mp ⟨q, hq, hd⟩
    rw [ar, kr]
    exact ⟨(prior m d f).1, (prior m d f).2, fun eq => past _ hN m d f eq⟩
  · unfold Cause IsTest
    rw [xr]
    dsimp only [r]
    rw [tr, er, ur, vr, pr, ir]
    exact computation.imp (fun j => ⟨j.1, j.2, sup _ hJ⟩) id

end Construction
end
end OrdinalRecursion.OrdinalSubset
