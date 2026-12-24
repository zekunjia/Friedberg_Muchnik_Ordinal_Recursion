module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityTrigger
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {low : sigmaOneCof β < projectum β}
  (d : Setup h low) {a b c l u : StrictCofinalityIndex β}
  {k j y t U P i Y p V w : Obj β}

theorem final_epoch (v : Epoch h (d.H a) (obj h l) V)
    (e : ∀ t ≥ b, Epoch h (d.H t) (obj h l) V)
    (f : d.Fires c u) (s : a ≤ u) : l ≤ c := by
  by_contra! lt
  have m := e (max b (next h u)) (le_max_left _ _)
  have z := m.2.1 (d.row u)
    (d.present ((next_gt h u).trans_le (le_max_right b (next h u)))) f.1
    (by rw [f.2,obj_mem]; exact lt)
  rw [d.time] at z
  exact least_le v (fun x t _ _ => by
    obtain ⟨r,v,rfl⟩ := d.read t
    rw [d.time,obj_mem]
    exact v.trans_le s) z

theorem retained (v : Epoch h (d.H a) (obj h l) V)
    (e : ∀ t ≥ b, Epoch h (d.H t) (obj h l) V)
    (f : d.Fires l a) (m : d.Selection a p Y U)
    (mask : ∀ y, Mem y U → Mem y (source h low) ∧ y ≠ oneObj h)
    (compat : Compatible d.E (d.G a) (fst p) U) :
    positive (d.A (fst p)) U := by
  intro x mx
  obtain ⟨i,b,t,X,_,ne,code,live,_,q⟩ := m
  by_contra off
  obtain ⟨r,u,W,ν,F,addr,hit⟩ := (d.missing (mask x mx).1 off).resolve_left (mask x mx).2
  rcases lt_trichotomy r a with early|rfl|late
  · have z := (d.prior_of_pass (d.atStage a).pass).mpr
      ⟨(obj_mem h _ _).mpr early,(d.atStage r).record⟩
    apply compat
    refine ⟨_,_,x,z,?_,?_,mx⟩
    · simp only [pairTriple,triple,fst_pair]
      change fst (snd (d.C r)) = fst p
      rw [addr,quintuple,snd_pair,fst_pair]
    · simpa only [response,pairTriple,triple,snd_pair,fst_pair] using hit
  · obtain ⟨_,_,_,_,_,_,z⟩ := q
    exact ne (quintuple_eq.mp (z.symm.trans addr)).2.1
  · obtain ⟨rfl,j,entries,r'⟩ := d.requested addr
    have lt : Mem (obj h a) j := by
      rcases r' with ⟨rfl,_⟩|⟨k,_,y,c,_,_⟩
      · exact (obj_mem h _ _).mpr late
      by_contra bad
      apply c.2.1
      exact ⟨_,d.present late,f.1,by rw [d.time];exact bad,
        by rw [f.2,obj_mem];exact (d.final_epoch v e y late.le).not_gt⟩
    have g := (d.data_eq a).trans q.top
    have protect : Protect h (fst p) j (d.row a) := by
      refine ⟨⟨f.1,?_⟩,?_,by rw [d.time]; exact lt,?_,?_⟩
      · rw [g,event,snd_pair]; exact pair_not_empty h _ _
      · rw [side,g,event,snd_pair,fst_pair]
      · rw [label,g,event,snd_pair,snd_pair,fst_pair]
        exact d.names.list.domain _ _ code
      · rw [layer,g,event,snd_pair,snd_pair,snd_pair]
        exact d.solution.live.time _ _ _ _ live
    have s := (entries.2 _ (d.present late)).1 protect
    simp only [d.time,label,layer,g,event,fst_pair,snd_pair] at s
    exact (d.reply addr).avoids _ _ _ _ ((obj_mem h _ _).mpr late) s code _ hit mx

def Finished (Y : Obj β) := ∃ n H, d.R n H ∧ Named h H Y

theorem finished_strict : StrictPredicate Mem d.Finished := by
  have y := (@Term.coord (Obj β) 1 0).lift.lift
  have n := (Term.last (v := coords (α := Obj β) 1)).lift
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  exact ((d.strict.apply n .last).conj
    (SigmaOne.matrix (bounded_named h Term.last.simple y.simple)).strict).ex.ex

theorem finished_iff {Y : Obj β} :
    d.Finished Y ↔ ∃ a, RealAction h (d.row a) ∧ fst (data (d.row a)) = Y := by
  constructor
  · rintro ⟨n, H, p, z, m, e⟩
    obtain ⟨a, rfl⟩ := of_cut h (p.1)
    obtain rfl := d.at_time a p
    obtain ⟨t, _, rfl⟩ := d.read m
    exact ⟨t, e⟩
  · rintro ⟨a, e⟩
    exact ⟨_, _, d.valid (next h a), _, d.present (next_gt h a), e⟩

theorem success {V e : Obj β}
    (g : d.B.J j (pair i (pair (oneObj h) e)))
    (v : ∀ t ≥ b, Epoch h (d.H t) (obj h l) V)
    (yes : d.Finished (input h l j V)) :
    ∃ U w, ¬ SectionOfCode h e (triple (tagSupport (input h l j V) (source h low)) U w) ∧
      positive (d.A i) U := by
  obtain ⟨a, f, y⟩ := d.finished_iff.mp yes
  have u : d.Fires l a := ⟨f.1, by rw [key, loc, y, input, fst_pair, fst_pair]⟩
  obtain ⟨p, U, w, z, r, m⟩ := d.action f
  rw [loc, y, input, fst_pair, snd_pair] at z
  obtain rfl := d.B.listed.single _ _ _ z g
  rw [y] at m r
  obtain ⟨_, ver, _, _, test⟩ := r
  rw [input, fst_pair, fst_pair, snd_pair] at ver
  have ne : oneObj h ≠ zeroObj h := (zero_ne_one h).symm
  simp only [Check, snd_pair, fst_pair, ne, false_and, false_or] at test
  obtain ⟨_, mask, q, ok⟩ := test
  refine ⟨U,w,q,?_⟩
  have retained := d.retained ver v u m
  rw [fst_pair] at retained
  exact retained mask ok

theorem finish {V e : Obj β} (bit : Bit h i) (en : d.Enabled (obj h l) j)
    (g : d.B.J j (pair i (pair (oneObj h) e)))
    (v : ∀ t ≥ b, Epoch h (d.H t) (obj h l) V)
    (yes : ∃ U w, ¬ SectionOfCode h e (triple (tagSupport (input h l j V) (source h low)) U w) ∧
      positive (d.A i) U) : d.Finished (input h l j V) := by
  obtain ⟨U, w, z, p⟩ := yes
  refine d.finished_iff.mpr (d.trigger (U := U) (w := w) g en v (fst_pair _ _ |>.symm ▸ bit) (by rw [fst_pair]; exact p) ?_)
  intro a _
  apply Or.inr
  simp only [fst_pair, snd_pair]
  exact ⟨(zero_ne_one h).symm, d.mask p, z, d.compatible a p⟩

theorem answers (i : Bool) :
    OppositeAnswers h (source h low) d.Finished (d.sides i) := by
  intro e
  obtain ⟨l, j, g, en⟩ := d.assign (pair (boolObj h i) (pair (oneObj h) e))
  obtain ⟨b, V, _, v⟩ := d.steady l ((cut_point h _).mp en.1)
  have bit : Bit h (boolObj h i) := by
    cases i
    · exact .inl rfl
    · exact .inr rfl
  exact ⟨input h l j V, d.success g v, d.finish bit en g v⟩

end OrdinalRecursion.Splitting.LowPriority.Setup
