module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongChart

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z u w a : Γ → Obj β}

noncomputable def packet (n S T D Q N V H : Obj β) :=
  pair (pair (pair n S) (pair T D)) (pair (pair Q N) (pair V H))

noncomputable def now (f : Obj β) := fst (fst (fst (f)))
noncomputable def size (f : Obj β) := snd (fst (fst (f)))
noncomputable def shown (f : Obj β) := fst (snd (fst (f)))
noncomputable def bad (f : Obj β) := snd (snd (fst (f)))
noncomputable def check (f : Obj β) := fst (fst (snd (f)))
noncomputable def narrow (f : Obj β) := snd (fst (snd (f)))
noncomputable def votes (f : Obj β) := fst (snd (snd (f)))
noncomputable def held (f : Obj β) := snd (snd (snd (f)))

theorem sn (s : Simple v x) : Simple v (fun w => now (x w)) :=
  simple_fst (simple_fst (simple_fst (s)))
theorem ss (s : Simple v x) : Simple v (fun w => size (x w)) :=
  simple_snd (simple_fst (simple_fst (s)))
theorem st (s : Simple v x) : Simple v (fun w => shown (x w)) :=
  simple_fst (simple_snd (simple_fst (s)))
theorem sd (s : Simple v x) : Simple v (fun w => bad (x w)) :=
  simple_snd (simple_snd (simple_fst (s)))
theorem sq (s : Simple v x) : Simple v (fun w => check (x w)) :=
  simple_fst (simple_fst (simple_snd (s)))
theorem sw (s : Simple v x) : Simple v (fun w => narrow (x w)) :=
  simple_snd (simple_fst (simple_snd (s)))
theorem sv (s : Simple v x) : Simple v (fun w => votes (x w)) :=
  simple_fst (simple_snd (simple_snd (s)))
theorem sh (s : Simple v x) : Simple v (fun w => held (x w)) :=
  simple_snd (simple_snd (simple_snd (s)))

namespace Chart
variable (d : Chart h l)

def Seen (_d : Chart h l) (f q : Obj β) :=
  ∃ k, Cut (projectum β) k ∧ RowAt (shown f) q k

def ChosenSide (i b : Obj β) :=
  (i = zeroObj h ∧ d.L.Side false b) ∨ (i = oneObj h ∧ d.L.Side true b)

def Clean (f b q : Obj β) :=
  ¬ Mem (triple (d.left b) (d.right b) q) (bad f)

def SmallAt (f q Y b n r : Obj β) :=
  Mem (pair (d.left Y) (pair (d.right Y) (quintuple (d.left b) (d.right b) q n r))) (narrow f)

def Safe (f b q : Obj β) :=
  ∀ a, Mem a (d.L.pred b) → ¬Mem b (d.L.pred a) → ∀ n, Cut (kappa β) n → ¬ Mem n (now f) →
    ∀ r, Cut (kappa β) r → d.L.Harm b a (stamp h l n r (turn h l (now f))) →
    d.SmallAt f q b a n r

def Match (f b q : Obj β) :=
  d.Active (size f) b ∧ d.ChosenSide (turn h l (now f)) b ∧
    d.Seen f (d.L.key b) ∧ Mem q (size f) ∧ d.Seen f q ∧ d.Clean f b q ∧ d.L.Turn b (now f) ∧ d.Safe f b q

def Keep (f r b q : Obj β) := d.Match f b q ∧ d.SmallAt f q b b (now f) r

def Vote (f r b : Obj β) := ∃ q, Mem q (size f) ∧ d.Keep f r b q

def Voted (f t b : Obj β) := Mem (triple (d.left b) (d.right b) t) (votes f)

def Agreed (f b : Obj β) :=
  ∀ a, Mem a (d.L.pred b) → ∀ t, Mem t (now f) → d.Voted f t a → d.L.Vote b a t

def Agrees (f r b : Obj β) :=
  ∀ a, Mem a (d.L.pred b) → ¬Mem b (d.L.pred a) → d.Vote f r a → d.L.Vote b a (now f)

def Error (f b : Obj β) :=
  d.Seen f (d.L.key b) ∧ ∃ q, Mem q (size f) ∧ d.Seen f q ∧
    ¬Mem (triple (d.left b) (d.right b) q) (check f)

def Cancel (f r b : Obj β) :=
  d.Active (size f) b ∧ d.L.Code b ∧ d.Agreed f b ∧ (¬d.Agrees f r b ∨ d.Error f b)

def Hit (f r b : Obj β) :=
  (∃ q, Mem q (size f) ∧ d.Match f b q) ∧ ¬d.Vote f r b ∧
    (∀ t, Mem t (now f) → ¬d.Voted f t b) ∧ d.Agrees f r b

noncomputable def side (b n : Obj β) :=
  Long.branch (d.L.Code b)
    (Long.branch (turn h l n = zeroObj h) (oneObj h) (zeroObj h)) (turn h l n)

def Action (f r b : Obj β) := d.Hit f r b ∨ d.Cancel f r b

def Protect (f r i q : Obj β) :=
  Mem (pair i q) (held f) ∨ i = turn h l (now f) ∧
    ∃ u, Mem u (size f) ∧ ∃ z, Mem z (size f) ∧ d.Keep f r (d.read u z) q

end Chart

end OrdinalRecursion.Splitting.LowLong
