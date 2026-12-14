module

public import Friedberg_Muchnik_Ordinal_Recursion.PairGreedy

namespace OrdinalRecursion.Greedy

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β q y r z : Ordinal.{u}} {A H M D e d : Obj β}

def shares (D e d : Obj β) : Prop :=
  ∃ a, Mem a D ∧ ∃ b, Mem b D ∧ ∃ c, Mem c D ∧ ∃ f, Mem f D ∧
    e = orderedObj a b ∧ d = orderedObj c f ∧ (a = c ∨ b = f)

theorem local_shares (D : Obj β) : LocalConflict (shares D) := by
  have t := @Term.coord (Obj β) 2
  have a := Term.last (v := coords (α := Obj β) 2)
  have b := Term.last (v := Bind (coords (α := Obj β) 2))
  have c := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
  have f := Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 2))))
  have left := (t 0).lift.lift.lift.lift.simple.eq (a.lift.lift.lift.simple_pair b.lift.lift)
  have right := (t 1).lift.lift.lift.lift.simple.eq (c.lift.simple_pair f)
  exact (Term.param D).simple.bex ((Term.param D).simple.bex ((Term.param D).simple.bex
    ((Term.param D).simple.bex (left.conj (right.conj
      ((Bounded.eq a.lift.lift.lift c.lift).disj (.eq b.lift.lift f)))))))

theorem shares_symm (D e d : Obj β) (he : shares D e d) : shares D d e := by
  obtain ⟨a, ha, b, hb, c, hc, f, hf, rfl, rfl, t⟩ := he
  exact ⟨c, hc, f, hf, a, ha, b, hb, rfl, rfl, t.imp Eq.symm Eq.symm⟩

def Edges (A : Obj β) : Prop :=
  A.val ⊆ ZFSet.prod (projectum β).toZFSet (projectum β).toZFSet

def edge (A : Obj β) (q y : Ordinal.{u}) : Prop :=
  ZFSet.pair q.toZFSet y.toZFSet ∈ A.val

def coordsOf (e : Obj β) (q y : Ordinal.{u}) : Prop :=
  e.val = ZFSet.pair q.toZFSet y.toZFSet

theorem Edges.bound (a : Edges A) (t : edge A q y) : q < projectum β ∧ y < projectum β := by
  obtain ⟨hq, hy⟩ := pair_mem_prod.mp (a t)
  exact ⟨toZFSet_mem_toZFSet_iff.mp hq, toZFSet_mem_toZFSet_iff.mp hy⟩

theorem Edges.coordinates (a : Edges A) (he : Mem e A) :
    ∃ q < projectum β, ∃ y < projectum β, coordsOf e q y := by
  obtain ⟨x, hx, t, ht, eq⟩ := mem_prod.mp (a he)
  obtain ⟨q, hq, rfl⟩ := mem_toZFSet_iff.mp hx
  obtain ⟨y, hy, rfl⟩ := mem_toZFSet_iff.mp ht
  exact ⟨q, hq, y, hy, eq⟩

theorem coordsOf.inj (eq : coordsOf e q y) (er : coordsOf e r z) : q = r ∧ y = z := by
  obtain ⟨a, b⟩ := pair_inj.mp (eq.symm.trans er)
  exact ⟨toZFSet_injective a, toZFSet_injective b⟩

theorem coordsOf.edge_iff (eq : coordsOf e q y) : edge A q y ↔ Mem e A := by
  unfold edge Mem
  rw [eq]

theorem coordsOf.shares_iff (h : IsSuccLimit β) (l : CofBelow β)
    (a : Edges A) (he : Mem e A) (hd : Mem d A)
    (eq : coordsOf e q y) (er : coordsOf d r z) :
    shares (point h (l.proper h)) e d ↔ q = r ∨ y = z := by
  constructor
  · rintro ⟨b, _, c, _, f, _, g, _, eb, ef, t⟩
    have e₁ := (congrArg Subtype.val eb).trans (orderedObj_val b c)
    have e₂ := (congrArg Subtype.val ef).trans (orderedObj_val f g)
    obtain ⟨b', c'⟩ := pair_inj.mp (eq.symm.trans e₁)
    obtain ⟨f', g'⟩ := pair_inj.mp (er.symm.trans e₂)
    rcases t with rfl | rfl
    · exact Or.inl (toZFSet_injective (b'.trans f'.symm))
    · exact Or.inr (toZFSet_injective (c'.trans g'.symm))
  · intro t
    obtain ⟨hq, hy⟩ := a.bound (eq.edge_iff.mpr he)
    obtain ⟨hr, hz⟩ := a.bound (er.edge_iff.mpr hd)
    refine ⟨point h (hq.trans (l.proper h)), (point_mem h _ _).mpr hq,
      point h (hy.trans (l.proper h)), (point_mem h _ _).mpr hy,
      point h (hr.trans (l.proper h)), (point_mem h _ _).mpr hr,
      point h (hz.trans (l.proper h)), (point_mem h _ _).mpr hz,
      Subtype.ext ?_, Subtype.ext ?_, t.imp (point_eq h _ _).mpr (point_eq h _ _).mpr⟩
    · rw [orderedObj_val]; exact eq
    · rw [orderedObj_val]; exact er

noncomputable def ranks (h : IsSuccLimit β) (l : CofBelow β) : Obj β :=
  ⟨inverseGraph (projectum β), inverseGraph_mem_S h (l.proper h)⟩

theorem coordsOf.rank (h : IsSuccLimit β) (l : CofBelow β) (eq : coordsOf e q y)
    {i : Ordinal.{u}} (hi : i < projectum β) :
    RowAt (ranks h l) e (point h (hi.trans (l.proper h))) ↔ code q y = i := by
  unfold RowAt Mem
  rw [orderedObj_val, eq]
  exact inverseGraph_iff.trans (mem_Q_pair.trans (and_iff_right hi))

theorem Edges.injection (h : IsSuccLimit β) (l : CofBelow β) (a : Edges A) :
    InjectionTable A (point h (l.proper h)) (ranks h l) := by
  constructor
  · intro e he
    obtain ⟨q, hq, y, hy, eq⟩ := a.coordinates he
    have hi := code_lt_projectum h hq hy
    exact ⟨point h (hi.trans (l.proper h)), (point_mem h _ _).mpr hi, (eq.rank h l hi).mpr rfl⟩
  · intro e he d hd i hi j hj ei dj
    obtain ⟨q, _, y, _, eq⟩ := a.coordinates he
    obtain ⟨r, _, z, _, er⟩ := a.coordinates hd
    obtain ⟨k, hk, rfl⟩ := (cut_iff h (l.proper h).le i).mp hi
    obtain ⟨t, ht, rfl⟩ := (cut_iff h (l.proper h).le j).mp hj
    rw [point_eq, ← (eq.rank h l hk).mp ei, ← (er.rank h l ht).mp dj, code_inj]
    constructor
    · rintro rfl
      exact eq.inj er
    · rintro ⟨rfl, rfl⟩
      exact Subtype.ext (eq.trans er.symm)

def Matching (h : IsSuccLimit β) (l : CofBelow β) (A H M : Obj β) : Prop :=
  let D := point h (l.proper h)
  Run h (shares D) A D (ranks h l) H M

theorem matching (h : IsSuccLimit β) (l : CofBelow β) (A : Obj β) :
    ∃ H M, Matching h l A H M :=
  let ⟨H, M, v, _⟩ := (local_shares (point h (l.proper h))).run h l A (ranks h l)
  ⟨H, M, v⟩

theorem bounded_matching (h : IsSuccLimit β) (l : CofBelow β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a r m : Γ → Obj β}
    (ha : Term v a) (hr : Term v r) (hm : Term v m) :
    Bounded Mem v (fun w => Matching h l (a w) (r w) (m w)) :=
  (local_shares (point h (l.proper h))).bounded_run h ha (.param _) (.param _) hr hm

theorem Matching.subset (h : IsSuccLimit β) (l : CofBelow β) (v : Matching h l A H M) :
    M.val ⊆ A.val :=
  fun _ hz => (v.2.1 (objOfMem (y := M) hz) hz).1

theorem Matching.edges (h : IsSuccLimit β) (l : CofBelow β) (v : Matching h l A H M) (a : Edges A) :
    Edges M := fun _ hz => a (v.subset h l hz)

theorem Matching.unique (h : IsSuccLimit β) (l : CofBelow β)
    {H' M' : Obj β} (v : Matching h l A H M) (w : Matching h l A H' M') :
    H = H' ∧ M = M' := Run.unique h l v w

theorem Matching.select (h : IsSuccLimit β) (l : CofBelow β) (v : Matching h l A H M)
    (a : Edges A) (q y : Ordinal.{u}) :
    edge M q y ↔ edge A q y ∧
      ∀ r z, Pairing.code r z < Pairing.code q y → (q = r ∨ y = z) → ¬edge M r z := by
  have hp := l.proper h
  have ord : (point h hp).val.IsOrdinal := isOrdinal_toZFSet _
  constructor
  · intro m
    have t : edge A q y := v.subset h l m
    let e := objOfMem (y := A) t
    have eq : coordsOf e q y := rfl
    obtain ⟨hq, hy⟩ := a.bound t
    have hi := code_lt_projectum h hq hy
    have ri := (eq.rank h l hi).mpr rfl
    have no := (Run.greedy h v ord (a.injection h l) (e := e) t
      ((point_mem h _ _).mpr hi) ri).mp m
    refine ⟨t, ?_⟩
    intro r z lt conflict mr
    let d := objOfMem (y := M) mr
    have er : coordsOf d r z := rfl
    have rj := (er.rank h l (lt.trans hi)).mpr rfl
    exact no ⟨d, mr, _, (point_mem h _ _).mpr lt, rj,
      (eq.shares_iff h l a (show Mem e A from t) (show Mem d A from v.subset h l mr) er).mpr conflict⟩
  · rintro ⟨t, rule⟩
    let e := objOfMem (y := A) t
    have eq : coordsOf e q y := rfl
    obtain ⟨hq, hy⟩ := a.bound t
    have hi := code_lt_projectum h hq hy
    have ri := (eq.rank h l hi).mpr rfl
    apply (Run.greedy h v ord (a.injection h l) (e := e) t
      ((point_mem h _ _).mpr hi) ri).mpr
    rintro ⟨d, md, j, hj, rj, c⟩
    obtain ⟨r, _, z, _, er⟩ := (v.edges h l a).coordinates md
    obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans hp).le j).mp hj
    have ek := (er.rank h l (hk.trans hi)).mp rj
    exact rule r z (ek.trans_lt hk)
      ((eq.shares_iff h l a (show Mem e A from t) (show Mem d A from v.subset h l md) er).mp c)
      (er.edge_iff.mpr md)

theorem Matching.unmatched (h : IsSuccLimit β) (l : CofBelow β) (v : Matching h l A H M)
    (a : Edges A) (t : edge A q y) (no : ∀ z, ¬edge M q z) :
    ∃ r < q, edge M r y := by
  by_contra bad
  apply no y
  refine (v.select h l a q y).mpr ⟨t, ?_⟩
  rintro r z lt (rfl | rfl) mr
  · exact no _ mr
  · exact bad ⟨r, (code_strictMono_left _).lt_iff_lt.mp lt, mr⟩

theorem Matching.independent (h : IsSuccLimit β) (l : CofBelow β) (v : Matching h l A H M)
    (a : Edges A) (e : edge M q y) (d : edge M r z) (c : q = r ∨ y = z) :
    q = r ∧ y = z := by
  rcases lt_trichotomy (Pairing.code q y) (Pairing.code r z) with lt | eq | gt
  · exact (((v.select h l a r z).mp d).2 _ _ lt (c.imp Eq.symm Eq.symm) e).elim
  · exact code_inj.mp eq
  · exact (((v.select h l a q y).mp e).2 _ _ gt c d).elim

end

end OrdinalRecursion.Greedy
