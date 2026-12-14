module

public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.History
public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Prefix

namespace OrdinalRecursion.NativeRun

@[expose] public section

open Ordinal Order ZFSet Decision

universe u
variable {β : Ordinal.{u}} {A : ObjRel4 β} {D H F x y z : Obj β}

theorem Valid.unique (s : Single A) (v : Valid A z D H) (w : Valid A z D F) : H = F := by
  induction D using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing H F with
  | h D ih =>
    apply v.1.ext w.1
    intro x y
    by_cases hx : Mem x D
    · have eq := ih x hx (v.restrict hx) (w.restrict hx)
      obtain ⟨a, ra, ea⟩ := v.2.2 x hx
      obtain ⟨b, rb, eb⟩ := w.2.2 x hx
      rw [← eq] at eb
      have ab := s z x _ (v.restrict hx) _ _ ea eb
      subst b
      exact ⟨fun r => v.1.unique ra r ▸ rb, fun r => w.1.unique rb r ▸ ra⟩
    · exact iff_of_false (fun r => hx (v.1.domain r)) (fun r => hx (w.1.domain r))

theorem Value.unique (s : Single A) {t : Obj β} (v : Value A z x y) (w : Value A z x t) :
    y = t := by
  obtain ⟨H, a, e⟩ := v
  obtain ⟨F, b, g⟩ := w
  have eq := a.unique s b
  subst F
  exact s z x H a y t e g

theorem Valid.exact (s : Single A) (v : Valid A z D H) :
    ExactGraph (Value A z) D H := by
  intro t
  constructor
  · intro ht
    obtain ⟨_, c, _⟩ := v.1
    obtain ⟨i, hi, y, _, rfl⟩ := c _ ht
    exact ⟨i, hi, y, v.at ht, rfl⟩
  · rintro ⟨i, hi, y, ey, rfl⟩
    obtain ⟨a, r, _⟩ := v.2.2 _ hi
    have eq := (v.at r).unique s ey
    subst a
    exact r

theorem restrict_exact {E : Obj β → Obj β → Prop} (e : ExactGraph E D H)
    (sub : x.val ⊆ D.val) : ExactGraph E x (cut x H) := by
  intro t
  rw [mem_cut]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply exists_congr
  intro y
  have hd : Mem i D := sub hi
  rw [Scale.exact_row e, and_iff_right hd]

theorem valid_of_exact (s : Single A) (hd : Cut (sigmaOneCof β) D)
    (g : ExactGraph (Value A z) D H)
    (rows : ∀ x, Mem x D → ∃ y, Value A z x y)
    {B : Obj β} (range : ∀ x, Mem x D → ∀ y, Value A z x y → Mem y B) :
    Valid A z D H := by
  refine ⟨⟨B, ?_, ?_⟩, hd, ?_⟩
  · intro t ht
    obtain ⟨i, hi, y, ey, rfl⟩ := (g t).mp ht
    exact ⟨i, hi, y, range i hi y ey, rfl⟩
  · intro i _ a _ b _ ra rb
    exact ((Scale.exact_row g).mp ra).2.unique s ((Scale.exact_row g).mp rb).2
  · intro i hi
    obtain ⟨y, ey⟩ := rows i hi
    refine ⟨y, (Scale.exact_row g).mpr ⟨hi, ey⟩, ?_⟩
    obtain ⟨F, v, a⟩ := ey
    have sub := ((isOrdinal_toZFSet _).mem hd).subset_of_mem hi
    have eq := exactGraph_unique (v.exact s) (restrict_exact g sub)
    rwa [← eq]

theorem history_iff (h : IsSuccLimit β) (n : Native4 Mem A)
    (s : Single A) (hd : Cut (sigmaOneCof β) D) :
    (∃! H, Valid A z D H) ↔ ∀ x, Mem x D → ∃ y, Value A z x y := by
  constructor
  · rintro ⟨H, v, _⟩ x hx
    obtain ⟨y, r, _⟩ := v.2.2 x hx
    exact ⟨y, v.at r⟩
  · intro rows
    have nt : Native2 Mem (Value A z) :=
      (value_native h n).apply (.param z) (.coord 0) (.coord 1)
    obtain ⟨δ, lt, eq⟩ := mem_toZFSet_iff.mp hd
    have iff (x : Obj β) : Mem x D ↔ Cut δ x := by unfold Mem Cut; rw [eq]
    obtain ⟨B, ok⟩ := proper_native_collection h lt nt
      (fun x hx => rows x ((iff x).mpr hx))
    have full : FunctionalOn (Value A z) D := by
      intro x hx
      obtain ⟨y, e⟩ := rows x hx
      exact ⟨y, e, fun _ t => t.unique s e⟩
    obtain ⟨H, g, uniq⟩ := proper_restriction h lt nt D eq.symm full
    refine ⟨H, valid_of_exact s hd g rows (B := B) ?_, fun _ v => uniq _ (v.exact s)⟩
    intro x hx y ey
    obtain ⟨t, ht, et⟩ := ok x ((iff x).mp hx)
    exact et.unique s ey ▸ ht

theorem values (h : IsSuccLimit β) (n : Native4 Mem A) (s : Single A) (t : Total A)
    (z : Obj β) : TotalOn (sigmaOneCof β) (Value A z) := by
  intro x hx
  induction x using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) with
  | h x ih =>
    have earlier : ∀ i, Mem i x → ∃ y, Value A z i y := by
      intro i hi
      exact (ih i hi ((isOrdinal_toZFSet _).isTransitive.mem_trans hi hx)).exists
    obtain ⟨H, v, _⟩ := (history_iff h n s hx).mpr earlier
    obtain ⟨y, e⟩ := t z x H v
    have he : Value A z x y := ⟨H, v, e⟩
    exact ⟨y, he, fun _ ev => ev.unique s he⟩

theorem histories (h : IsSuccLimit β) (n : Native4 Mem A) (s : Single A) (t : Total A)
    (z : Obj β) : TotalOn (sigmaOneCof β) (Valid A z) := by
  intro x hx
  apply (history_iff h n s hx).mpr
  intro i hi
  exact (values h n s t z i ((isOrdinal_toZFSet _).isTransitive.mem_trans hi hx)).exists

theorem recursion (h : IsSuccLimit β) (n : Native4 Mem A) (s : Single A) (t : Total A) :
    Native3 Mem (Valid A) ∧ Native3 Mem (Value A) ∧
    ∀ z, TotalOn (sigmaOneCof β) (Valid A z) ∧ TotalOn (sigmaOneCof β) (Value A z) :=
  ⟨valid_native h n, value_native h n, fun z => ⟨histories h n s t z, values h n s t z⟩⟩

end

end OrdinalRecursion.NativeRun
