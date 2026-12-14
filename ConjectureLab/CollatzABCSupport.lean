module

public import ConjectureLab.CollatzABCInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The radical after removing powers of two and three

When the product has the indicated support, only one copy of each
prime is needed. We keep the radical of the remaining factor so
that square divisors there will improve the bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H : ℕ}

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_le (hn : 0 < n) : rad n ≤ n := Nat.le_of_dvd hn (rad_dvd _)

theorem prime_rad {p n : ℕ} (hp : p.Prime) (d : p ∣ n) (hn : 0 < n) :
    p ∣ rad n :=
  Finset.dvd_prod_of_mem id (hp.mem_primeFactors d hn.ne')

theorem rad_support (pw : 0 < w) (pb : 0 < b)
    (d : n ∣ 2^t*3^u*(w*b)) : rad n ≤ 6*rad w*b := by
  have rp := rad_pos w
  have pos : 0 < 6*rad w*b := by positivity
  apply Nat.le_of_dvd pos
  apply (Nat.prod_primeFactors_dvd_iff (n:=n) pos.ne').mpr
  intro p mem
  have hp := Nat.prime_of_mem_primeFactors mem
  have dv := (Nat.dvd_of_mem_primeFactors mem).trans d
  refine hp.mem_primeFactors ?_ pos.ne'
  rcases hp.dvd_mul.mp dv with left|right
  · have small : p ∣ 6 := by
      rcases hp.dvd_mul.mp left with two|three
      · exact (hp.dvd_of_dvd_pow two).trans (by decide : 2 ∣ 6)
      · exact (hp.dvd_of_dvd_pow three).trans (by decide : 3 ∣ 6)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left small _) _
  · rcases hp.dvd_mul.mp right with one|two
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime_rad hp one pw) _) _
    · exact dvd_mul_of_dvd_right two _

theorem RadicalBound.all (f : RadicalBound m L) (ha : 0 < a) (hb : 0 < b)
    (sum : a+b = c) (cop : Nat.Coprime a b) :
    c^m ≤ (rad (a*b*c))^m * max c (L^m) := by
  rcases le_or_gt L c with le|gt
  · exact (f a b c ha hb sum cop le).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  exact ((Nat.pow_le_pow_left gt.le _).trans (le_max_right _ _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (rad_pos _)))

end
end ABC
end ConjectureLab.Collatz
