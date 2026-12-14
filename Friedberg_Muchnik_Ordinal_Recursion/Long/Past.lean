module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Spec
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Image

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule High Decision TableCheck Single

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {E : Obj β → Obj β → Prop}
  {N S H G X : Γ → Obj β} {n s a u r x : Obj β}

noncomputable def image (t : Labels h l ρ) (s x : Obj β) : Snapshot β :=
  profile t s (Input.unpack (snd (fst (fst x)))) (fst (snd (fst x)))

theorem simple_image (t : Labels h l ρ) (d : Simple v S) (x : Simple v X) :
    Snapshot.SimpleFields v (fun w => image t (S w) (X w)) :=
  simple_profile t d (Input.simple_unpack (simple_snd (simple_fst (simple_fst x))))
    (simple_fst (simple_snd (simple_fst x)))

theorem image_record (t : Labels h l ρ) (s : Obj β) (b : Input β) (i j χ K A w : Obj β) :
    image t s (Batch.record (Eval.pair i b.pack) j χ K A w) = profile t s b j := by
  simp only [image, Batch.record, Eval.quintuple, fst_pair, snd_pair, Input.unpack_pack]

def Projects (t : Labels h l ρ) (s x y : Obj β) : Prop := y = (image t s x).pack

theorem projection (t : Labels h l ρ) (s : Obj β) : Projection (Projects t s) :=
  ⟨(Term.coord 1).simple.eq
    (simple_image t (Term.param s).simple (Term.coord 0).simple).pack,
    fun _ _ _ a b => a.trans b.symm⟩

def Past (t : Labels h l ρ) (E : Obj β → Obj β → Prop) (n H s G : Obj β) : Prop :=
  View h l E (Projects t s) n H G

theorem past_strict (t : Labels h l ρ) (e : Presentation E) (hn : Term v N) (hh : Term v H)
    (hs : Term v S) (hg : Term v G) :
    SigmaTwo Mem v (fun w => Past t E (N w) (H w) (S w) (G w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have i := Term.last (v := v)
  have x := Term.last (v := Bind v)
  have a := (bounded_relationOn hn (.param (projectumObj h l)) hh).conj
    (covered_bounded hn (.param (projectumObj h l)) hh)
  have b := (bounded_relationOn hn (.param (pool h l)) hg).conj
    (covered_bounded hn (.param (pool h l)) hg)
  have p := Term.last.simple.eq (simple_image t hs.lift.lift.lift.simple x.lift.simple).pack
  have err := ((prior_native e).apply hh.lift.lift.lift i.lift.lift x.lift).conj
    (.matrix ((Bounded.rowAt hg.lift.lift.lift i.lift.lift .last).conj p.neg))
  exact (SigmaOne.strict (.matrix a)).conj ((SigmaOne.strict (.matrix b)).conj
    (.rejection err.ex.ex.ex))

variable {t : Labels h l ρ} {H G G' : Obj β}

theorem Past.unique (e : Presentation E) (p : Past t E n H s G) (q : Past t E n H s G') :
    G = G' := View.unique h l e (projection t s) p q

theorem past_exists (t : Labels h l ρ) (e : Presentation E)
    (m : Batch.Names h l n H) (cs : Cut (projectum β) s) :
    ∃! G, Past t E n H s G := by
  obtain ⟨a, rfl⟩ := of_cut h m.1
  obtain ⟨G, g⟩ := view_exists h l e (projection t s) (n := a) (H := H)
    ⟨m.2.1, m.2.2.1⟩ (by
      rintro i x y ⟨j, u, v⟩ ⟨k, w, z⟩
      obtain rfl := m.2.2.2 i _ _ u w
      exact e.list.single _ _ _ v z) (by
      intro i x _
      exact ⟨(image t s x).pack, Profile.small t _ _ cs, rfl⟩)
  exact ⟨G, g, fun _ q => Past.unique e q g⟩

theorem Past.read (p : Past t E n H s G) (v : Prior E H r x) :
    prior h l G r = image t s x := by
  obtain ⟨k, m, f⟩ := v
  have hr := (p.1.1.row m).1
  obtain ⟨b, hb, z⟩ := p.2.1.2 _ hr
  have a : Prior E H r x := ⟨k, m, f⟩
  have e : b = (image t s x).pack := View.value h l (P := Projects t s) p a z
  have u : lookup h (pool h l) (fun w => RowAt G r w) = b :=
    lookup_eq h hb z (fun _ _ q => Eq.trans (View.value h l (P := Projects t s) p a q) e.symm)
  rw [prior, u, e, Snapshot.unpack_pack]

theorem Past.read_record (p : Past t E n H s G) {b : Input β} {i j χ K A w : Obj β}
    (v : Prior E H r (Batch.record (Eval.pair i b.pack) j χ K A w)) :
    prior h l G r = profile t s b j := (p.read v).trans (image_record _ _ _ _ _ _ _ _ _)

end
end OrdinalRecursion.Long
