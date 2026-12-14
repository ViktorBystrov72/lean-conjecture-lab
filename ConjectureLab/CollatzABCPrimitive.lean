module

public import ConjectureLab.CollatzABCSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Normalize the triple without paying for its common divisor twice

Take the difference between the two large terms as one summand.
Dividing the difference by the gcd cancels exactly the multiplier
needed when passing back to the original height.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H : ℕ}

theorem RadicalBound.lift (f : RadicalBound m L) (pa : 0 < a) (pb : 0 < b)
    (pg : 0 < k) (pw : 0 < w) (cop : Nat.Coprime a b)
    (prod : k*a * (k*(a+b)) = 2^t*3^u*w) :
    (k*(a+b))^m ≤ (6*rad w*(k*b))^m * max (k*(a+b)) (L^m) := by
  have dv : a*b*(a+b) ∣ 2^t*3^u*(w*b) := by
    rw [← mul_assoc,← prod]
    exact ⟨k*k,by ring⟩
  have rd := rad_support pw pb dv
  have scale : k*rad (a*b*(a+b)) ≤ 6*rad w*(k*b) :=
    (Nat.mul_le_mul_left k rd).trans_eq (by ring)
  have hi := f.all pa pb rfl cop
  rw [mul_pow k]
  refine (Nat.mul_le_mul_left _ hi).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left scale _)
    (max_le_max (Nat.le_mul_of_pos_left _ pg) le_rfl)

theorem RadicalBound.difference (f : RadicalBound m L) (px : 0 < x) (ph : 0 < h)
    (pw : 0 < w) (sum : x+h = y) (prod : x*y = 2^t*3^u*w) :
    y^m ≤ (6*rad w*h)^m * max y (L^m) := by
  let g := Nat.gcd x h
  let a := x/g
  let b := h/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have ex : g*a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eh : g*b = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ey : g*(a+b) = y := by rw [mul_add,ex,eh,sum]
  have pa : 0 < a := Nat.pos_of_mul_pos_left (ex.symm ▸ px : 0 < g*a)
  have pb : 0 < b := Nat.pos_of_mul_pos_left (eh.symm ▸ ph : 0 < g*b)
  have step := f.lift pa pb pg pw (Nat.coprime_div_gcd_div_gcd pg)
    (t:=t) (u:=u) (by rw [ex,ey,prod])
  rwa [ey,eh] at step

end
end ABC
end ConjectureLab.Collatz
