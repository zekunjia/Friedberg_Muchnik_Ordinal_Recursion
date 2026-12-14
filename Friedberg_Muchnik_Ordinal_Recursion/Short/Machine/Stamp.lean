module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Program
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Realize

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l}

structure Machine (B : Base h l) where
  E : Obj β → Obj β → Prop
  present : Presentation E
  L : ObjRel4 β
  z : Obj β
  A : Obj β → Obj β → Prop
  M : ObjRel3 β
  sol : Solution h l (kappa β) E L (Program B E) z A M

theorem machine (B : Base h l) : Nonempty (Machine B) := by
  obtain ⟨E, e⟩ := presentation h l.1.le
  obtain ⟨L, z, A, M, a⟩ := realize h l (kappa_lt_projectum h l) e (program_strict B e)
  exact ⟨⟨E, e, L, z, A, M, a⟩⟩

namespace Machine

variable (D : Machine B) {n H X C s Y w k a r b u : Obj β}

def Past (n H : Obj β) := NameRule.Pass (RecordRule.ByName D.E D.M) (projectumObj h l) n H
def Rec (n X : Obj β) := RecordRule.Record (projectumObj h l) D.E D.M n X
def Meta (X m : Obj β) :=
  Mem m (pool h l) ∧ Project h l X m ∧ Archived h l D.E D.L D.z m

theorem rec_step (p : D.Rec n X) : Cut (kappa β) n ∧ ∃ H, D.Past n H ∧ D.M n H X := by
  obtain ⟨k, ⟨hn, H, v, Y, e, t⟩, g⟩ := p
  obtain rfl := D.present.list.single _ _ _ e g
  exact ⟨hn, H, v, t⟩

theorem step_rec (hn : Cut (kappa β) n) (v : D.Past n H) (a : D.M n H X) :
    D.Rec n X := by
  obtain ⟨k, p, _⟩ := D.present.inverse X
  exact ⟨k, ⟨hn, H, v, X, p, a⟩, p⟩

theorem rec_unique {X' : Obj β} (x : D.Rec n X) (y : D.Rec n X') : X = X' :=
  RecordRule.unique h D.present _ D.sol.rule _ _ _ x y

theorem packet_pool {i v j : Bool} (d : ThinKey h D.E k) (ha : Mem a (pool h l))
    (hr : Mem r (pool h l)) (hb : Mem b (pool h l)) (hu : Mem u (pool h l)) :
    Mem (packet k (boolObj h i) (boolObj h v) (boolObj h j) a r b u) (pool h l) :=
  pool_pair h l (pool_pair h l (pool_pair h l (in_pool h l (d.cut h D.present)) (bit_pool h l _))
    (pool_pair h l (bit_pool h l _) (bit_pool h l _)))
    (pool_pair h l (pool_pair h l ha hr) (pool_pair h l hb hu))

theorem stamp {i v j : Bool} {y : Obj β} (d : ThinKey h D.E k)
    (ha : Mem a (pool h l)) (hr : Mem r (pool h l)) (hb : Mem b (pool h l))
    (hu : Mem u (pool h l)) (hs : Cut (sigmaOneCof β) s) (hy : ResponseRow h l Y y)
    (eq : fst C = packet k (boolObj h i) (boolObj h v) (boolObj h j) a r b u)
    (arch : boolObj h v = oneObj h → boolObj h j = oneObj h → y = domain h l →
      Cut (projectum β) u ∧ ∀ U X, D.E u U → D.L D.z (boolObj h i) s X →
        ∃ W, Tail h U r W ∧ ¬ FullSupport (projectum β) (meet W X)) :
    ∃ m, D.Meta (Eval.pairTriple C s Y w) m := by
  have small := response_small h l hy
  refine ⟨Eval.triple (fst C) s y, store_small h l ?_ hs small,
    (project_record h l).2 ⟨y, small, hy, rfl⟩, ?_⟩
  · rw [eq]
    exact D.packet_pool d ha hr hb hu
  · simp only [Archived, eq, Eval.triple, packet, smallKey, visiting, sending,
      High.tripleTail, support,
      side, High.field, marker, fst_pair, snd_pair]
    exact ⟨d, fun x y z => ⟨(arch x y z).1, hs, (arch x y z).2⟩⟩

theorem stamped_blank {i v : Bool} (d : ThinKey h D.E k) (ha : Mem a (pool h l))
    (hr : Mem r (pool h l)) (hb : Mem b (pool h l)) (hu : Mem u (pool h l)) :
    ∃ m, D.Meta (Eval.pairTriple
      (blank h (packet k (boolObj h i) (boolObj h v) (zeroObj h) a r b u))
      (zeroObj h) (zeroObj h) w) m := by
  refine D.stamp (j := false) (v := v) (i := i) d ha hr hb hu
    ((cut_point h h.pos).2 (sigmaOneCof_limit h).pos) (.inl ⟨rfl, rfl⟩) (fst_pair _ _) ?_
  exact fun _ z => (zero_ne_one h z).elim

theorem row_exists {i W ν J : Obj β} (p : Single.Answer h (kappa β) D.E D.L D.z i W ν J s Y) :
    ∃ y, ResponseRow h l Y y := by
  by_cases a : Y = zeroObj h
  · exact ⟨_, .inl ⟨a, rfl⟩⟩
  obtain ⟨y, u, t⟩ := p.row a
  exact ⟨y, .inr ⟨a, u, t⟩⟩

end Machine

end OrdinalRecursion.Short
