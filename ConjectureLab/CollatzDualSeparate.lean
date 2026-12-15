module

public import ConjectureLab.CollatzDualTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary thresholds cannot cut a sufficiently small interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem unequal (a : j < b) (t s : ℕ) : 2^t*3^j ≠ 2^s*3^b := by
  intro e
  have h := dvd_pow_self 3 (by omega : b-j≠0)
  have g : 2^t=2^s*3^(b-j) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^j by positivity)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel a.le,e]
  have w : 3 ∣ 2^t := g ▸ dvd_mul_of_dvd_right h _
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow w)

theorem stable (a : j < b) (l : (3^b+1)*r < 2^t)
    (u : y ≤ 2^t*3^j+r) (g : 2^t*3^j ≤ y+r) (s : ℕ) :
    y < 2^s*3^b ↔ 2^t*3^j < 2^s*3^b := by
  have z := Nat.le_mul_of_pos_right (2^t) (by positivity : 0 < 3^j)
  rw [add_mul,one_mul] at l
  by_cases c : 2^s ≤ r
  · have m := Nat.mul_le_mul_right (3^b) c
    rw [mul_comm r] at m
    omega
  let w := 2^(min t s)
  have p : r < w := by
    unfold w
    rw [min_def]
    split <;> omega
  have e : w ∣ 2^t*3^j := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_left _ _)) _
  have f : w ∣ 2^s*3^b := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_right _ _)) _
  rcases lt_or_gt_of_ne (unequal a t s) with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub f e)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub e f)
  omega

end
end ConjectureLab.Collatz.BinaryReadings
