module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.WholeGraphs

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet

universe u
variable {β : Ordinal.{u}}

def TotalOn (γ : Ordinal.{u}) (E : Obj β → Obj β → Prop) : Prop :=
  ∀ x, Cut γ x → ∃! y, E x y

structure Exhaustion (h : IsSuccLimit β) (V : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem V
  domain : ∀ i v, V i v → Cut (sigmaOneCof β) i
  total : TotalOn (sigmaOneCof β) V
  transitive : ∀ i v, V i v → v.val.IsTransitive
  increasing : ∀ i j v w, V i v → V j w → Mem i j → v.val ⊆ w.val
  covers : ∀ x : Obj β, ∃ i v, V i v ∧ Mem x v

namespace ExhaustionProof

noncomputable def unionCode : RudExpr 1 := .overPairs (.var 0) (.var 0)

noncomputable def flatten (G : Obj β) : Obj β := unionCode.evalObj ![G]

theorem mem_flatten {x : ZFSet.{u}} {G : Obj β} :
    x ∈ (flatten G).val ↔ ∃ a b, ZFSet.pair a b ∈ G.val ∧ x ∈ b := by
  simp only [flatten, unionCode, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.eval]
  rfl

variable {f : Ordinal.{u} → Ordinal.{u}}

def Along (f : Ordinal.{u} → Ordinal.{u}) (x y : Obj β) : Prop :=
  ∃ z, Graph (sigmaOneCof β) f x z ∧ Stage z y

theorem along_native (hf : NativeMap β (sigmaOneCof β) β f) : Native2 (@Mem β) (Along f) := by
  have x := @Term.coord (Obj β) 2 0
  have y := @Term.coord (Obj β) 2 1
  exact ((hf.native.apply x.lift .last).conj (SigmaOne.stage .last y.lift)).ex

theorem along_eq (h : IsSuccLimit β) (hf : NativeMap β (sigmaOneCof β) β f) {i : Ordinal.{u}}
    (hi : i < sigmaOneCof β) (y : Obj β) :
    Along f (point h (hi.trans_le hf.dom)) y ↔ y.val = C (f i) := by
  constructor
  · rintro ⟨z, ⟨j, _, e, g⟩, stage⟩
    have ji : j = i := toZFSet_injective e
    subst j
    obtain ⟨k, _, t, eq⟩ := (stage_iff h).1 stage
    rw [toZFSet_injective (g.trans t)]
    exact eq
  · intro eq
    exact ⟨point h (hf.maps i hi), ⟨i, hi, rfl, rfl⟩,
      (stage_iff h).2 ⟨f i, hf.maps i hi, rfl, eq⟩⟩

theorem along_total (h : IsSuccLimit β) (hf : NativeMap β (sigmaOneCof β) β f) :
    TotalOn (sigmaOneCof β) (@Along β f) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (cut_iff h hf.dom x).1 hx
  exact ⟨fine h (hf.maps j hj), (along_eq h hf hj _).2 rfl,
    fun y e => Subtype.ext ((along_eq h hf hj y).1 e)⟩

def Approx (f : Ordinal.{u} → Ordinal.{u}) (s V : Obj β) : Prop :=
  Cut (sigmaOneCof β) s ∧ ∃ t G, SuccessorGraph s t ∧
  Restricted (sigmaOneCof β) (Along f) t G ∧ V = flatten G

theorem approx_native (h : IsSuccLimit β) (hf : NativeMap β (sigmaOneCof β) β f) :
    Native2 (@Mem β) (Approx f) := by
  have r := restriction_native h hf.dom (along_native hf) (along_total h hf)
  have s := @Term.coord (Obj β) 2 0
  have V := @Term.coord (Obj β) 2 1
  have t := Term.last (v := coords (α := Obj β) 2)
  have G := Term.last (v := Bind (coords (α := Obj β) 2))
  have l := unionCode.simple (a := fun w => ![w.2]) (v := Bind (Bind (coords 2)))
    (by intro i; have e : i = 0 := Subsingleton.elim _ _; subst i; exact G.simple)
  have a := SigmaOne.matrix (Bounded.successor s.lift.lift t.lift)
  exact (SigmaOne.matrix (Bounded.cut h hf.dom s)).conj
    (a.conj ((r.apply t.lift G).conj (.matrix (V.lift.lift.simple.eq l)))).ex.ex

theorem approx_total (h : IsSuccLimit β) (hf : NativeMap β (sigmaOneCof β) β f) :
    TotalOn (sigmaOneCof β) (@Approx β f) := by
  intro s a
  obtain ⟨j, hj, rfl⟩ := (cut_iff h hf.dom s).1 a
  have sj := (sigmaOneCof_limit h).succ_lt hj
  let t := point h (sj.trans_le hf.dom)
  have ok : Allowed (sigmaOneCof β) t :=
    ⟨(cut_point h _).2 sj, fun _ hx => toZFSet_subset_toZFSet_iff.2 sj.le hx⟩
  obtain ⟨G, g, only⟩ := restriction_total h (along_native hf) (along_total h hf) ok
  have su : SuccessorGraph (point h (hj.trans_le hf.dom)) t := by
    apply (successor_iff _ _).2
    change insert j.toZFSet j.toZFSet = (succ j).toZFSet
    rw [succ_eq_add_one, toZFSet_add_one]
  refine ⟨flatten G, ⟨a, t, G, su, g, rfl⟩, ?_⟩
  rintro _ ⟨_, t', F, su', r, rfl⟩
  have e : t' = t := Subtype.ext (((successor_iff _ _).1 su').symm.trans
    ((successor_iff _ _).1 su))
  subst t'
  exact congrArg flatten (only F r)

theorem approx_iff (h : IsSuccLimit β) (hf : NativeMap β (sigmaOneCof β) β f)
    {s V : Obj β} (e : Approx f s V) (x : ZFSet.{u}) :
    x ∈ V.val ↔ ∃ i : Ordinal.{u}, (i.toZFSet ∈ s.val ∨ i.toZFSet = s.val) ∧ x ∈ C (f i) := by
  obtain ⟨cs, t, G, su, ⟨ad, graph⟩, rfl⟩ := e
  have st := (successor_iff _ _).1 su
  rw [mem_flatten]
  constructor
  · rintro ⟨a, b, g, xb⟩
    obtain ⟨q, qt, y, m, eq⟩ := (graph (objOfMem (y := G) g)).1 g
    obtain ⟨aq, by'⟩ := ZFSet.pair_inj.1
      (show ZFSet.pair a b = ZFSet.pair q.val y.val from congrArg Subtype.val eq)
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hf.dom q).1 (ad.2 _ qt)
    have ty := (along_eq h hf hi y).1 m
    refine ⟨i, ?_, by rw [← ty, ← by']; exact xb⟩
    change i.toZFSet ∈ t.val at qt
    rw [← st, mem_insert_iff] at qt
    exact qt.symm
  · rintro ⟨i, r, m⟩
    have it : i.toZFSet ∈ t.val := by rw [← st, mem_insert_iff]; exact r.symm
    let q := objOfMem (y := t) it
    have hi : i < sigmaOneCof β := toZFSet_mem_toZFSet_iff.1 (ad.2 q it)
    let y := fine h (hf.maps i hi)
    have g := (graph (Eval.pair q y)).2
      ⟨q, it, y, (along_eq h hf hi _).2 rfl, rfl⟩
    exact ⟨_, _, g, m⟩

end ExhaustionProof

open ExhaustionProof

theorem native_exhaustion (h : IsSuccLimit β) : ∃ V, Exhaustion h V := by
  obtain ⟨_, f, hf, cof⟩ := recCof_spec h (γ := β) le_rfl
  refine ⟨Approx f, approx_native h hf, fun _ _ g => g.1, approx_total h hf, ?_, ?_, ?_⟩
  · intro s V g y hy x hx
    obtain ⟨i, r, m⟩ := (approx_iff h hf g y).1 hy
    exact (approx_iff h hf g x).2 ⟨i, r, (C_transitive _).mem_trans hx m⟩
  · intro s t V W g u e x hx
    obtain ⟨i, r, m⟩ := (approx_iff h hf g x).1 hx
    have o := (cut_top h t).1 (toZFSet_subset_toZFSet_iff.2 hf.dom u.1)
    refine (approx_iff h hf u x).2 ⟨i, .inl ?_, m⟩
    exact r.elim (fun a => o.isTransitive.mem_trans a e) (fun a => a.symm ▸ e)
  · intro x
    obtain ⟨k, bk, m⟩ := mem_fine h x
    obtain ⟨s, bs, le⟩ := cof k bk
    let q := point h (bs.trans_le hf.dom)
    obtain ⟨V, e, _⟩ := approx_total h hf q ((cut_point h _).2 bs)
    exact ⟨q, V, e, (approx_iff h hf e x.val).2 ⟨s, .inr rfl, C_mono le m⟩⟩

end OrdinalRecursion
