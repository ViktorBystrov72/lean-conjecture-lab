module

public import ConjectureLab.CollatzCoalescencePolynomial

/-!
# Exact extrapolation from one period after a fixed prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset Frontier

variable {L h g p d y b : ℕ}

def advance (L h p d y r q : ℕ) :=
  ∑ b ∈ range (d-p), coeff L h d y b *
    ∑ i ∈ range (b+1), q.choose (i+1)*table r (period (d-1)) i b

theorem progress (c : Cut L g p) (f : Settled L h d) (r q y : ℕ) :
    let t := period (d-1)
    (windows L (h+(r+t*q)) d y).card = (windows L (h+r) d y).card +
      ∑ j ∈ range q, ∑ b ∈ range (d-p), coeff L h d y b * (r+t*j).choose b := by
  dsimp only
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,← add_assoc r,← add_assoc h,window_stride c f,ih,sum_range_succ,add_assoc]

theorem extrapolation (c : Cut L g p) (f : Settled L h d) (r q y : ℕ) :
    (windows L (h+(r+period (d-1)*q)) d y).card =
      (windows L (h+r) d y).card + advance L h p d y r q := by
  rw [progress c f,sum_comm,advance]
  apply congrArg ((windows L (h+r) d y).card + ·)
  exact sum_congr rfl fun b _ => by rw [← mul_sum,row_sum]

theorem formula (c : Cut L g p) (f : Settled L h d) (k y : ℕ) :
    let t := period (d-1)
    let r := k%t
    (windows L (h+k) d y).card =
      (∑ a ∈ seeds L h d, cell (oddSteps h a) (orbit shortcut h a) r (d-oddSteps h a) y)
      + advance L h p d y r (k/t) := by
  dsimp only
  rw [← count f]
  conv_lhs => rw [← Nat.mod_add_div k (period (d-1))]
  exact extrapolation c f _ _ _

theorem diagonal (r t b : ℕ) : table r t b b = t^b := by
  induction b with
  | zero => simp [table]
  | succ b ih =>
    rw [table,sum_range_succ,ih,show b+1-b=1 by omega,Nat.choose_one_right,pow_succ]
    have e : (∑ a ∈ range b, table r t b a * t.choose (b+1-a)) = 0 :=
      sum_eq_zero fun a v => by rw [table_vanish (mem_range.mp v),zero_mul]
    rw [e,zero_add]

theorem leading_newton (c : Cut L g p) (f : Settled L h d) (e : d=p+(b+1))
    (u : ¬3 ∣ y) (r : ℕ) :
    coeff L h d y b * table r (period (d-1)) b b =
      (seeds L g p).card * (period (d-1))^b := by
  rw [coeff_top c f e u,diagonal]

theorem affine_step (c : Cut L g p) (f : Settled L h (p+1)) (u : ¬3 ∣ y) (k : ℕ) :
    (windows L (h+k+period p) (p+1) y).card =
      (windows L (h+k) (p+1) y).card + (seeds L g p).card := by
  simpa only [Nat.succ_sub_one,Nat.add_sub_cancel_left,sum_range_one,Nat.choose_zero_right,
    mul_one,coeff_top c f (b:=0) rfl u] using window_stride c f k y

theorem at_minimum (c : Cut L h p) (k y : ℕ) :
    (windows L (h+k) p y).card =
      ((seeds L h p).filter fun a => (2^k*y)%3^p = (orbit shortcut h a)%3^p).card := by
  rw [count c.ready,card_filter]
  exact sum_congr rfl fun a v => by rw [c.weight a v,Nat.sub_self,cell_no_odds]

end ConjectureLab.Collatz.Coalescence
