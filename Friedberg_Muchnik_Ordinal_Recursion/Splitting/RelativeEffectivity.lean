module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeStages

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

variable {s c a k i : ℕ → ℕ}

theorem owner_total (t : Total B s) (h : Total B c) (v : Total B i) :
    Total B (fun n => owner (s n) (c n) (i n)) := Total.left.comp (read_total t h v)

theorem length_total (t : Total B s) (h : Total B c) (v : Total B i) :
    Total B (fun n => lengthAt (s n) (c n) (i n)) :=
  Total.left.comp (Total.right.comp (read_total t h v))

theorem res_total (t : Total B s) (h : Total B c) (v : Total B i) :
    Total B (fun n => restraint (s n) (c n) (i n)) :=
  Total.right.comp (Total.right.comp (read_total t h v))

theorem side_total (v : Total B k) : Total B (fun n => side (k n)) :=
  choose_total (test (Total.left.comp v)) (Total.const 1) (Total.const 2)

theorem listed_dec (t : Total B s) (h : Total B c) (v : Total B i) :
    Dec B (fun n => listed (s n) (c n) (i n)) := (test (owner_total t h v)).neg

theorem assigned_total (t : Total B s) (h : Total B c) (v : Total B i) :
    Total B (fun n => assigned (s n) (c n) (i n)) := by
  unfold assigned
  apply choose_total _ (Total.const 2) (Total.const 1)
  unfold protect
  apply someBelow t
  let u : Total B _ := Total.left
  let w : Total B _ := Total.right
  apply (before (v.comp u) (res_total (t.comp u) (h.comp u) w)).conj
  apply (equal (side_total w) (Total.const 1)).conj
  apply allBelow w
  let b := u.comp u
  exact (before (v.comp b) (res_total (t.comp b) (h.comp b) w)).neg

variable (T : Tests B)

theorem result_dec {o w : ℕ → ℕ} (t : Total B s) (h : Total B c)
    (r : Total B k) (v : Total B i) (p : Total B o) (q : Total B w) :
    Dec B (fun n => T.result (index (k n)) (i n) (o n) (w n)
      (portion (s n) (c n) (side (k n)))) := by
  apply T.compute (P := fun n => portion (s n) (c n) (side (k n)))
    (Total.right.comp r) v p q
  intro n j d b
  exact equal (owner_total (t.comp d) (h.comp d) b) (side_total (r.comp d))

theorem agree_dec (t : Total B s) (h : Total B c) (r : Total B k) (v : Total B i) :
    Dec B (fun n => agree T (s n) (c n) (k n) (i n)) := by
  unfold agree
  have bit_total := (listed_dec t h v).val
  let u : Total B _ := Total.left
  let w : Total B _ := Total.right
  apply someBelow (t.sum (Total.const 1))
  apply (result_dec T (t.comp u) (h.comp u) (r.comp u) (v.comp u) (bit_total.comp u) w).conj
  apply allBelow (w.sum (Total.const 1))
  apply allBelow (Total.const 2)
  let b := u.comp (u.comp u)
  exact (result_dec T (t.comp b) (h.comp b) (r.comp b) (v.comp b) w (w.comp u)).implies
    (equal w (bit_total.comp b))

theorem target_total (t : Total B s) : Total B (fun n => target (s n)) :=
  Total.left.comp (Total.right.comp t)

theorem extend_dec (t : Total B s) (h : Total B c) (r : Total B k) :
    Dec B (fun n => extend T (s n) (c n) (k n)) := by
  unfold extend
  apply (test (Total.left.comp t)).neg.conj
  apply (equal r (target_total t)).conj
  apply allBelow ((length_total t h r).sum (Total.const 1))
  exact agree_dec T (t.comp Total.left) (h.comp Total.left) (r.comp Total.left) Total.right

theorem cell_total (b : Total B f) (t : Total B s) (h : Total B c) (v : Total B i) :
    Total B (fun n => cell T f (s n) (c n) (i n)) := by
  have e : Dec B (fun n => enter f (s n) (c n) (i n)) :=
    (test (Total.left.comp t)).conj ((test (b.comp (Total.right.comp t))).conj
      ((equal v (target_total t)).conj (test (owner_total t h v))))
  exact (choose_total e (assigned_total t h v) (owner_total t h v)).pair
    (choose_total (extend_dec T t h v)
      (((length_total t h v).sum (Total.const 1)).pair (t.sum (Total.const 1)))
      (Total.right.comp (read_total t h v)))

theorem state_total (b : Total B f) : Total B (state T f) := by
  apply loop (L := fun _ t c => table (t+1) (cell T f t c)) (Total.const 0) Total.id
  let a : Total B _ := Total.left.comp Total.right
  let d : Total B _ := Total.right.comp Total.right
  apply table_total (F := fun n => cell T f _ _) (a.sum (Total.const 1))
  exact cell_total T b (a.comp Total.left) (d.comp Total.left) Total.right

end
end OrdinalRecursion.Splitting.Numerical.Routing
