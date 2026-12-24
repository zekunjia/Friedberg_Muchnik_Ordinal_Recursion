module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOffers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanBound

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}} {F Y : Obj height.{u} → Prop}
  {E : Obj height.{u} → Obj height → Prop}

theorem restrict_selection (h : IsSuccLimit β) (b : height < β) {R : Obj β → Obj β → Prop}
    (n : Native2 Mem R) (dom : ∀ x y, R x y → Cut omegaOne x)
    (cod : ∀ x y, R x y → Cut omegaOne y) (t : ∀ x, Cut omegaOne x → ∃ y, R x y) :
    ∃ f, InternalMap height omegaOne omegaOne f ∧
      ∀ i, ∀ hi : i < omegaOne, ∃ j, ∃ hj : j < omegaOne,
        f i = j ∧ R (up b (idx hi)) (up b (idx hj)) := by
  have l := one_lt_alpha.trans proper
  obtain ⟨W, w, sub, total⟩ := uniformization h R n
  obtain ⟨f, maps, e⟩ := graph_of_total h (l.trans b).le (l.trans b).le
    (fun _ _ a => dom _ _ (sub _ _ a)) (fun _ _ a => cod _ _ (sub _ _ a))
    (fun x c => total x (t x c))
  change W = Graph omegaOne f at e
  subst W
  have m : NativeMap β omegaOne omegaOne f := ⟨(l.trans b).le, (l.trans b).le, maps, w⟩
  have g := AlephOmega.raised_internal (isSuccLimit_add β isSuccLimit_omega0) h
    (lt_add_of_pos_right _ omega0_pos) m
  obtain ⟨G, d⟩ := g.graph
  have s := small_graph one_lt_alpha le_rfl maps (G := G) (f := f) d
  exact ⟨f, ⟨l, l, maps, ⟨G.val, S_mono proper.le s⟩, d⟩,
    fun i a => ⟨_, maps i a, rfl, sub _ _ ⟨i, a, rfl, rfl⟩⟩⟩

def AboveUse (h : IsSuccLimit β) (b : height < β) (E : Obj height.{u} → Obj height → Prop)
    (Y F : Obj height → Prop) (M N : Obj β) :=
  ∃ U, Mem U (base h b) ∧ ∃ L, Mem L (base h b) ∧ ∃ Q, Mem Q (base h b) ∧
    ∃ z, Mem z (base h b) ∧ AboveTop h b Y M U ∧ AboveTop h b F N L ∧
      Included Q L ∧ Mem z N ∧ ¬ Raised E (Eval.pair U Q) z

theorem above_use (h : IsSuccLimit β) (b : height < β) (M N : Obj height.{u}) :
    AboveUse h b E Y F (up b M) (up b N) ↔ Use E Y F M N := by
  have eq (X Z : Obj height) : Eval.pair (up b X) (up b Z) = up b (Eval.pair X Z) := rfl
  have sub (X Z : Obj height) : Included (up b X) (up b Z) ↔ Included X Z := by
    constructor
    · exact fun p x m => p (up b x) m
    · exact fun p x m => p (objOfMem (y := X) m) m
  unfold AboveUse AboveTop Use Output
  simp only [base_exists, base_all, eq, raised_up, sub]
  rfl

theorem bounded_use (h : IsSuccLimit β) (b : height < β)
    (y : Matrix Y) (f : Matrix F) (n : Native2 Mem E)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {m t : Γ → Obj β}
    (hm : Term v m) (ht : Term v t) :
    Bounded Mem v (fun w => AboveUse h b E Y F (m w) (t w)) := by
  let Z := base h b
  have U := (Term.last (v := v)).lift.lift.lift
  have L := (Term.last (v := Bind v)).lift.lift
  have Q := (Term.last (v := Bind (Bind v))).lift
  have a := bounded_top h b y hm.lift.lift.lift.lift U
  have d := bounded_top h b f ht.lift.lift.lift.lift L
  have r := (n.bounded_raised h limit b .last (Term.last (v := Bind (Bind (Bind v)))).lift
    ).subst_last (U.simple_pair Q)
  have p := (bounded_included Q.simple L.simple).conj
    ((Bounded.mem .last ht.lift.lift.lift.lift).conj r.neg)
  exact (Term.param Z).simple.bex ((Term.param Z).simple.bex ((Term.param Z).simple.bex
    ((Term.param Z).simple.bex (a.conj (d.conj p)))))

theorem bound_function (y : Matrix Y) (f : Matrix F)
    (n : Native2 Mem E) (r : Reduces E Y F) :
    ∃ g, InternalMap height omegaOne omegaOne g ∧
      ∀ i, ∀ hi : i < omegaOne, ∀ j, ∀ hj : j < omegaOne, g i ≤ j →
        Use E Y F (segment hi) (segment hj) := by
  have h := isSuccLimit_add height.{u} isSuccLimit_omega0
  have b : height.{u} < height + ω := lt_add_of_pos_right _ omega0_pos
  have p := proper.trans b
  let R := fun x t => ∃ M N, Graph omegaOne alephL x M ∧ Graph omegaOne alephL t N ∧
    AboveUse h b E Y F M N
  have a : Native2 Mem R := by
    have M := (Term.last (v := coords (α := Obj (height.{u} + ω)) 2)).lift
    have l := (enumeration h p).bounded (Term.coord (0 : Fin 2)).lift.lift M
    have k := (enumeration h p).bounded (Term.coord (1 : Fin 2)).lift.lift .last
    exact (SigmaOne.matrix (l.conj (k.conj (bounded_use h b y f n M .last)))).ex.ex
  have dom : ∀ x t, R x t → Cut omegaOne x :=
    fun _ _ ⟨_, _, ⟨i, hi, e, _⟩, _⟩ => mem_toZFSet_iff.mpr ⟨i, hi, e⟩
  have cod : ∀ x t, R x t → Cut omegaOne t :=
    fun _ _ ⟨_, _, _, ⟨j, hj, e, _⟩, _⟩ => mem_toZFSet_iff.mpr ⟨j, hj, e⟩
  have all : ∀ x, Cut omegaOne x → ∃ t, R x t := by
    intro x c
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (one_lt_alpha.trans p).le _).mp c
    obtain ⟨j, hj, u⟩ := use_exists y f r hi
    exact ⟨up b (idx hj), up b (segment hi), up b (segment hj), ⟨i, hi, rfl, rfl⟩,
      ⟨j, hj, rfl, rfl⟩, (above_use h b _ _).mpr u⟩
  obtain ⟨g, k, t⟩ := restrict_selection h b a dom cod all
  refine ⟨g, k, ?_⟩
  intro i hi j hj le
  obtain ⟨s, hs, eq, M, N, u, v, w⟩ := t i hi
  obtain rfl : M = up b (segment hi) := u.right_unique ⟨i, hi, rfl, rfl⟩
  obtain rfl : N = up b (segment hs) := v.right_unique ⟨s, hs, rfl, rfl⟩
  exact use_mono f ((above_use h b _ _).mp w) (segment_cut hj) (segment_incl hs hj (eq ▸ le))

end
end OrdinalRecursion.Splitting.Friedman
