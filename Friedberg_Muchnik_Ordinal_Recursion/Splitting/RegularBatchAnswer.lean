module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchResponse
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchSpec

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

variable (D : Machine h l E U) {y : Obj β}

theorem imposed {M : Obj β} (en : Enough h Rq Rs L z B b)
    (mj : Mem j (fst B)) (rq : Rq B j (zeroObj h) i W)
    (mk : Mem k (fst B)) (rs : Rs B k (zeroObj h) i M)
    (e : L z i t X) (s : ¬ RegularMatch.Wide (meet (meet W M) X))
    (cw : Mem y W) (cm : Mem y M) (cx : Mem y X) : Mem y b := by
  obtain ⟨a, g⟩ := least_exists s
  have r : Restriction h Rq Rs L z B (triple j k t) a := by
    simp only [Restriction, triple, tripleTail, field, fst_pair, snd_pair]
    exact ⟨mj, mk, i, W, M, X, rq, rs, e, g⟩
  have m := g.2.1 y (mem_meet.mpr ⟨mem_meet.mpr ⟨cw, cm⟩, cx⟩)
  exact ((ZFSet.isOrdinal_toZFSet _).mem en.1).isTransitive.mem_trans m (en.2.2 _ _ r)

theorem reply_small (f : D.Reply z Q R) (m : Mem a b) :
    ∃ H, InjectionTable (snd R) b H := by
  obtain ⟨_, _, _, _, _, g⟩ := D.reply_info f
  let A := (ops h).singleton a
  have eq {x y : Obj β} (e : RowAt (productObj (snd R) A) x y) : y = a := by
    obtain ⟨u, v, p, _, q⟩ := productObj_iff.mp e
    exact (pair_eq.mp p).2.trans (((ops h).singleton_spec _ _).mp q)
  refine ⟨productObj (snd R) A,
    fun x u => ⟨a, m, productObj_iff.mpr ⟨x, a, rfl, u, ((ops h).singleton_spec _ _).mpr rfl⟩⟩,
    ?_⟩
  exact fun x d y e _ _ _ _ v w =>
    ⟨fun _ => (eq v).trans (eq w).symm, fun _ => D.hit_single ((g x).mp d) ((g y).mp e)⟩

theorem reply_choice (hd : projectumCof β = projectum β)
    (f : D.Reply (pair i z) (ticket W b K j) R)
    (c : Enough h Rq Rs D.Lives z B b) (mj : Mem j (fst B))
    (rq : Rq B j (zeroObj h) i W)
    (keep : ¬ U z (pair i (ticket W b K j))) :
    Answer h l T Rs V D.Lives (Previous D Rq) z G B (zeroObj h) b i W (snd R) := by
  obtain ⟨q, A, e, u, v, g⟩ := D.reply_info f
  have inW (y) (m : Mem y (snd R)) : Mem y W ∧ ¬ Mem y b := by
    obtain ⟨_, Q', p, t, n, _⟩ := D.edge v ((g y).mp m)
    obtain rfl := D.names.list.single _ _ _ (D.first_info p).2 e
    simpa only [ticket, triple, field, snd_pair, fst_pair] using And.intro t n
  have live (y t X) (m : Mem y (snd R)) (s : D.Lives z i t X) : Mem y X := by
    obtain ⟨T,b,rfl⟩ := s
    refine D.survives ((g y).mp m) ?_ b
    rintro ⟨Q',e',r⟩
    rw [snd_pair,fst_pair,D.names.list.single _ _ _ e' e] at r
    exact keep r
  refine ⟨fun _ m => (inW (objOfMem (y := snd R) m) m).1,
    reply_small D f c.2.1, ?_, ?_⟩
  · intro big empty
    have wide := big _ _ ⟨A, v, rfl⟩
    have cut : Cut (projectum β) (field 1 (ticket W b K j)) := by
      rw [ticket, triple, field, field, snd_pair, fst_pair]
      exact c.1
    obtain ⟨y, m⟩ := D.assigned hd u v cut (by rw [ticket, triple, fst_pair]; exact wide)
    exact mem_not_zero h y (empty ▸ (g y).mpr m)
  · intro k M mk rs s y m f
    unfold Large at s
    push Not at s
    obtain ⟨t, X, x, w⟩ := s
    exact (inW y m).2 (imposed c mj rq mk rs x w (inW y m).1 f (live y t X m x))

variable (p : Programs h Rq Rs V) (c : Plan h Rq Rs D.Lives P F)
  (fix : ∀ x, U z x ↔ ¬ Genuine h l E Rq F z x)

include p c fix

theorem answer (hd : projectumCof β = projectum β) (e : Reached h l E F z n G)
    (m : Installed h F z n G (record B r b K S w)) (a : Mem j (fst B)) (q : Rq B j r i W) :
    (∃! Y, Respond D Rq z (record B r b K S w) j Y) ∧
    ∀ Y, Respond D Rq z (record B r b K S w) j Y →
      Answer h l T Rs V D.Lives (Previous D Rq) z G B r b i W Y := by
  obtain ⟨f,rfl,rfl,rfl,rfl,rfl⟩ := unpack m
  obtain ⟨_, pr, en, _⟩ := c.valid _ _ _ _ f
  obtain ⟨R, t, _⟩ := D.reply_total (pair i z) (ticket W (bound w) (triple n G w) j)
  have ok := c.genuine p e f a q
  refine ⟨⟨_, respond D q t, fun _ => respond_unique D p pr a (zero_index h) q t⟩, ?_⟩
  intro Y d
  obtain rfl := respond_unique D p pr a (zero_index h) q t d
  exact reply_choice D hd t en a q (fun g => (fix _).mp g ok)

theorem account (i y : Obj β) (cy : Cut (projectum β) y) :
    ¬D.Oracle z i y ↔ y = oneObj h ∨ ∃ n X,
      RecordRule.Record (point h (Matched.proper h l)) E (Installed h F z) n X ∧
      Omitted Rq (Respond D Rq z) X i y := by
  rw [D.oracle_iff z i cy]
  apply or_congr_right
  constructor
  · rintro ⟨q, Q, t, m, e, no⟩
    have a := not_not.mp (mt (fix _).mpr no)
    obtain ⟨n, G, w, j, W, rfl, r, f, k, u⟩ := c.real a
    obtain ⟨R, s, _⟩ := D.reply_total (pair i z) (ticket W (bound w) (triple n G w) j)
    have v := (record_iff D.names).mpr ⟨G, r, install f⟩
    exact ⟨n, _, v, _, _, _, _, _, _, j, W, snd R, rfl, k, u, respond D u s,
      D.reply_exact s e m⟩
  · rintro ⟨n,X,d,_,_,_,_,_,_,j,W,Y,rfl,m,q,v,u⟩
    obtain ⟨G, a, k⟩ := (record_iff D.names).mp d
    obtain ⟨f,rfl,rfl,rfl,rfl,rfl⟩ := unpack k
    obtain ⟨_, pr, _, _⟩ := c.valid _ _ _ _ f
    obtain ⟨R, s, _⟩ := D.reply_total (pair i z) (ticket W (bound _) (triple n G _) j)
    obtain rfl := respond_unique D p pr m (zero_index h) q s v
    obtain ⟨q', _, e, _, _, g⟩ := D.reply_info s
    exact ⟨q', _, _, (g _).mp u, e, fun t => (fix _).mp t (c.genuine p a f m q)⟩

end OrdinalRecursion.Splitting.RegularBatch
