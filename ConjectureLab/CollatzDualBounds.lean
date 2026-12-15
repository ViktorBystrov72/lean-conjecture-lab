module

public import ConjectureLab.CollatzDualSeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control the selected start and every point to its right
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem Seed.close_left (f : Seed x t d) (l : 3^d*3^d ≤ r) : close t d r x := by
  intro j h
  have e : 3^(d-j)*orbit grow j x ≤ 2^t := by
    have g := grow_lower (orbit grow j x) (d-j)
    rwa [← grow_add,Nat.add_sub_of_le h,f.clock.hit] at g
  have b : 3^d*orbit grow j x ≤ 2^t*3^j := by
    calc
      _ = 3^(d-j)*orbit grow j x*3^j := by
        rw [mul_right_comm,← pow_add,Nat.sub_add_cancel h]
      _ ≤ _ := Nat.mul_le_mul_right _ e
  refine ⟨b.trans (by omega),?_⟩
  have a := f.eq
  rw [mul_add,mul_one] at a
  have q := Nat.mul_le_mul_left (3^d) (grow_lower x j)
  have s := (Nat.mul_le_mul_left (3^d) (Nat.pow_le_pow_right
    (by decide : 0 < 3) h)).trans l
  linarith only [q,s,Nat.mul_le_mul_right (3^j) ((Nat.le_add_right _ _).trans_eq a.symm)]

def radius (d n m : ℕ) := (3+3^d)^(d+n)*(3^d*(m+1))

theorem radius_left (d n m : ℕ) : 3^d*3^d ≤ radius d n m := by
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (Nat.le_add_right 3 (3^d)) d).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem Seed.start_right (f : Seed x t d) (a : 0 < i) (b : i ≤ m) :
    ∃ z, 0 < z ∧ z ≤ 3^d*(m+1) ∧ 3^d*(x+i) = 2^t+z := by
  have q := Nat.mul_le_mul_left (3^d) (show 1 ≤ i by omega)
  have s := Nat.mul_le_mul_left (3^d) b
  have v := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  have w := f.eq
  rw [mul_add,mul_one] at w
  rw [mul_one] at q
  refine ⟨3^d*(x+i)-2^t,?_⟩
  rw [mul_add,mul_add,mul_one]
  have : 0 < 2^d := by positivity
  omega

theorem Seed.right (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : radius d n m < 2^t) (h : j ≤ d+n) :
    2^t*3^j < 3^d*orbit grow j (x+i) ∧
    3^d*orbit grow j (x+i) ≤ 2^t*3^j+radius d n m := by
  obtain ⟨z,u,w,c⟩ := f.start_right a b
  have l : (3+3^d)^j*z ≤ radius d n m :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) h) w
  obtain ⟨s,p,v,e⟩ := tail c u (l.trans_lt g)
  omega

end
end ConjectureLab.Collatz.BinaryReadings
