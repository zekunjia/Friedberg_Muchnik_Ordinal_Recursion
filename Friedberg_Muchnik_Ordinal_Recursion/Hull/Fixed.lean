module

public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.Collapse

@[expose] public section

namespace OrdinalRecursion
open Ordinal Order ZFSet MatrixTest StageListing

universe u
variable {β η μ : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

namespace Hull

def Fixed (H : Set (Obj β)) : Set (Obj β) :=
  {x | ∃ hx : x ∈ H, collapse (H := H) ⟨x, hx⟩ = x.val}

theorem fixed_base {T : ZFSet.{u}} (t : T.IsTransitive)
    (base : ∀ x : Obj β, x.val ∈ T → x ∈ H) (x : Obj β) (hx : x.val ∈ T) :
    x ∈ Fixed H := by
  induction x using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) with
  | h x ih =>
    refine ⟨base x hx, ZFSet.ext fun z => ?_⟩
    rw [mem_collapse]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨_, eq⟩ := ih y.val hy (t.mem_trans hy hx)
      exact eq.symm ▸ (show y.val.val ∈ x.val from hy)
    · intro hz
      obtain ⟨m, eq⟩ := ih (objOfMem (y := x) hz) hz (t.mem_trans hz hx)
      exact ⟨⟨_, m⟩, hz, eq⟩

theorem fixed_basis (hd : Hull H) : BasisClosed (Fixed H) := by
  rintro i x y ⟨hx, ex⟩ ⟨hy, ey⟩
  obtain ⟨z, ez, ec⟩ := hd.collapse_binary (FamilyBasis.basisExpr i) ⟨x, hx⟩ ⟨y, hy⟩
  rw [ex, ey] at ec
  have eq : (FamilyBasis.basisExpr i).evalObj ![x, y] = z.val := by
    apply Subtype.ext
    rw [ez, RudExpr.evalObj]
    apply congrArg (FamilyBasis.basisExpr i).eval
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j
  rw [eq]
  exact ⟨z.property, ec.trans ez.symm⟩

noncomputable def imageObj (hd : Hull H) (h : IsSuccLimit β) (x : H) : Obj β :=
  ⟨collapse x, hd.collapse_mem_S h x⟩

theorem imageObj_surj (hd : Hull H) (h : IsSuccLimit β) (eq : height H = β) :
    Function.Surjective (hd.imageObj h) := by
  intro z
  have m : z.val ∈ collapsed H := by rw [hd.condensation h, eq]; exact z.property
  obtain ⟨x, ex⟩ := mem_range.mp m
  exact ⟨x, Subtype.ext ex⟩

theorem fixed_call (hd : Hull H) (h : IsSuccLimit β)
    (e : RudExpr (n + 3)) (a : Fin n → Obj β)
    (single : ∀ x y z, Holds e a x y → Holds e a x z → y = z)
    (ha : ∀ i, a i ∈ Fixed H)
    (x y : Obj β) (hx : x ∈ Fixed H) (hy : y ∈ H) (p : Holds e a x y) :
    y ∈ Fixed H := by
  choose m eq using ha
  obtain ⟨mx, ex⟩ := hx
  let b : Fin n → H := fun i => ⟨a i, m i⟩
  have fa : (fun i => hd.imageObj h (b i)) = a := funext fun i => Subtype.ext (eq i)
  have fx : hd.imageObj h ⟨x, mx⟩ = x := Subtype.ext ex
  have val := collapse_forward hd e b ⟨x, mx⟩ ⟨y, hy⟩ (hd.imageObj h) (fun _ => rfl) p
  rw [fa, fx] at val
  exact ⟨hy, congrArg Subtype.val (single _ _ _ val p)⟩

theorem down_of_fixed (hf : H ⊆ Fixed H)
    (z : Obj β) (hz : z ∈ H) (x : Obj β) (hx : Mem x z) : x ∈ H := by
  obtain ⟨m, eq⟩ := hf hz
  have h : x.val ∈ collapse (H := H) ⟨z, m⟩ := by rw [eq]; exact hx
  obtain ⟨y, _, ey⟩ := mem_collapse.mp h
  obtain ⟨_, hy⟩ := hf y.property
  exact (show y.val = x from Subtype.ext (hy.symm.trans ey)) ▸ y.property

end Hull

theorem search_selector (h : IsSuccLimit β) (u : Uniformization β) :
    ∃ P, Unary P ∧ Selects h P := by
  obtain ⟨P, n, sub, tot⟩ := u (SectionOfCode h) (FixedPoint.native h (universalTable_spec h))
  refine ⟨P, ⟨n, ?_⟩, ?_⟩
  · exact fun x y z a b => (tot x ⟨y, sub x y a⟩).unique a b
  · intro x s
    obtain ⟨y, hy, _⟩ := tot x s
    exact ⟨y, hy, sub x y hy⟩

theorem CofBelow.proper_of_uniformization (h : IsSuccLimit β) (lo : CofBelow β)
    (u : Uniformization β) : projectum β < β := by
  obtain ⟨P, p, r⟩ := search_selector h u
  obtain ⟨n, e, a, rfl⟩ := represent h p.native
  let : Nonempty (Set.Iio β) := ⟨⟨0, h.pos⟩⟩
  obtain ⟨γ, hγ⟩ := common_stage (F := fun i : Set.Iio β => C i)
    (fun _ _ hi => C_mono hi) (v := fun i => (a i).val) (by
      intro i
      rw [← S_eq_iUnion_C h]
      exact (a i).property)
  refine lo.proper_of_hulls h (fun _ _ => Pairing.code_lt_projectum h)
    (fun _ mc om _ _ => Pairing.code_lt_cardinal h mc om) u p r γ.val γ.property ?_
  intro η μ l _ he E d
  let H := {x | ∃ k, E k x}
  have ne : H.Nonempty := ⟨(ops h).empty, d.contains _ (empty_mem_S l)⟩
  have hd := Hull.of_search h ne d.basis (d.search h r)
  have base := Hull.fixed_base (H := H) (S_transitive η) d.contains
  have fa : ∀ i, a i ∈ Hull.Fixed H := by
    intro i
    apply base
    rw [← C_eq_S l]
    exact C_mono he.le (hγ i)
  apply Hull.down_of_fixed (H := H)
  intro z hz
  refine d.least _ base hd.fixed_basis ?_ z hz
  rintro x y hx val
  exact hd.fixed_call h e a p.single fa x y hx (d.select x y hx.choose val) val

end OrdinalRecursion
