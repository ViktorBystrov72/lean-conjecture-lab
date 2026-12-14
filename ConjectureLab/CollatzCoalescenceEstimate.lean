module

public import ConjectureLab.CollatzCoalescenceMissed

/-!
# An explicit error at a cut with one prefix weight
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset

variable {L h p : ℕ}

structure Cut (L h p : ℕ) : Prop where
  ready : Settled L h p
  weight : ∀ a ∈ seeds L h p, oddSteps h a = p

theorem dist_sum {S : Finset ℕ} {f : ℕ → ℕ} {m b : ℕ}
    (e : ∀ a ∈ S, Nat.dist (f a) m ≤ b) :
    Nat.dist (∑ a ∈ S, f a) (S.card*m) ≤ S.card*b := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.dist]
  | @insert a S h ih =>
    have u := e a (mem_insert_self _ _)
    have v := ih (fun _ w => e _ (mem_insert_of_mem w))
    rw [sum_insert h,card_insert_of_notMem h,add_mul,one_mul,add_mul,one_mul]
    unfold Nat.dist at *
    omega

theorem single_error (h p k d a y : ℕ) :
    Nat.dist (3^p * cell p a k (d+1) y) (size (h+k) (d+1) y) ≤
      (3^p+h)*size (h+k) d y := by
  have u := (cell_error p a k d y).trans
    (Nat.mul_le_mul_left _ (size_mono (Nat.le_add_left k h) d y))
  have v := size_shift h k d y
  have w := size_mono (Nat.le_add_left k h) (d+1) y
  rw [add_mul]
  unfold Nat.dist at *
  omega

theorem Cut.main (c : Cut L h p) (k d y : ℕ) :
    (covered L h p k (p+d) y).card =
      ∑ a ∈ seeds L h p, cell p (orbit shortcut h a) k d y := by
  rw [cover_sum c.ready (Nat.le_add_right _ _)]
  exact sum_congr rfl fun a v => by rw [c.weight a v,Nat.add_sub_cancel_left]

def loss (L h p : ℕ) :=
  (seeds L h p).card*(3^p+h) + 3^p*((L+1)*h.choose (p+1))

theorem estimate_add (c : Cut L h p) (k d y : ℕ) :
    Nat.dist (3^p * (windows L (h+k) (p+(d+1)) y).card)
      ((seeds L h p).card * size (h+k) (d+1) y) ≤ loss L h p * size (h+k) d y := by
  rw [partition L h p,c.main,mul_add,mul_sum,loss,add_mul,mul_assoc,mul_assoc (3^p)]
  have u := dist_sum (S:=seeds L h p) (f:=fun a => 3^p*cell p (orbit shortcut h a) k (d+1) y)
    (fun _ _ => single_error h p k d _ y)
  have v := Nat.mul_le_mul_left (3^p) (missed_bound L h p k d y)
  unfold Nat.dist at *
  omega

theorem estimate (c : Cut L h p) {k d : ℕ} (l : h ≤ k) (v : 0 < d) (y : ℕ) :
    Nat.dist (3^p * (windows L k (p+d) y).card)
      ((seeds L h p).card * size k d y) ≤ loss L h p * size k (d-1) y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  exact estimate_add c k d y

end ConjectureLab.Collatz.Coalescence
