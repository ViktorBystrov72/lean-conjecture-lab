module

public import ConjectureLab.CollatzPeriodLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-!
# Widely separated clocks on high Collatz cycles

Above a floor polynomial in H, two distinct positive linear readings
cannot be within distance H. This estimate does not assume a bound on
the height ratio or on the absolute size of either reading.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Prefixes
open Finset

open Periods
variable {n p z q k h a b i j : ℕ}

/-- Floor exponent for a clock window of width at most 2^h. -/
def cutoff (h : ℕ) := 23 * (9 + 74*(h+12))

private theorem gap_small (lap : Lap n p)
    (high : ∀ x ∈ vertices n p, 2 ^ cutoff h ≤ x) :
    2^(74*(h+12)) * gap p (oddSteps p n) < 1 := by
  let e := 74*(h+12)
  have upper := lap.bound.trans (periodic_track.cost (cutoff h) lap.sub high)
  have coeff : (97/100 : ℝ)^23 ≤ 1/2 := by norm_num
  have shrink := pow_le_pow_left₀ (by positivity) coeff (9+e)
  rw [← pow_mul, div_pow 1 2, one_pow, pow_add 2 9] at shrink
  have mul := mul_le_mul_of_nonneg_left shrink (by norm_num : (0:ℝ) ≤ 267)
  have le : gap p (oddSteps p n) ≤ 267 * (1/(2^9 * 2^e)) := upper.trans mul
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at le
  change 2^e * gap p (oddSteps p n) < 1
  generalize (2:ℝ)^e = w at le ⊢
  linarith only [le]

private theorem separation (pos : 0 < a+b) (hi : i = a*p + b*oddSteps p n)
    (hj : j = a*q + b*oddSteps q z) (lt : i < j) (le : j ≤ i + 2^h)
    (small : 2^(74*(h+12)) * |gap q (oddSteps q z) - gap p (oddSteps p n)| < 1) :
    False := by
  let Q := Real.sqrt ((2:ℝ)^(h+12))
  have sq : Q^2 = 2^(h+12) := Real.sq_sqrt (by positivity)
  have bound : 4096*((j-i:ℕ):ℝ) ≤ Q^2 := by
    rw [sq, pow_add, mul_comm ((2:ℝ)^h)]
    exact_mod_cast Nat.mul_le_mul_left 4096 (show j-i ≤ 2^h by omega)
  have clock : 4 * ((2^h:ℕ) : ℝ) ≤ 2^(74*(h+12)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have inc := increment hi hj lt le (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right clock (abs_nonneg _)) small)
  have far := inc.separation pos bound
  rw [show Q^148 = (2:ℝ)^(74*(h+12)) by rw [show 148 = 2*74 by decide, pow_mul,
    sq, ← pow_mul, mul_comm (h+12)]] at far
  exact small.not_ge far

theorem high_clocks (pos : 0 < a+b) (c : Lap n p) (d : Lap z q)
    (left : ∀ x ∈ vertices n p, 2 ^ cutoff h ≤ x)
    (right : ∀ x ∈ vertices z q, 2 ^ cutoff h ≤ x)
    (hi : i = a*p + b*oddSteps p n) (hj : j = a*q + b*oddSteps q z)
    (close : j ≤ i + 2^h) (back : i ≤ j + 2^h) : i = j := by
  have small := gap_small c left
  have tiny := gap_small d right
  have diff : 2^(74*(h+12)) * |gap q (oddSteps q z) - gap p (oddSteps p n)| < 1 := by
    rw [← abs_of_pos (by positivity : (0:ℝ) < 2^(74*(h+12))), ← abs_mul, mul_sub]
    have power : (0:ℝ) < 2^(74*(h+12)) := by positivity
    generalize (2:ℝ)^(74*(h+12)) = w at power small tiny ⊢
    exact abs_lt.mpr ⟨by linarith only [small, mul_pos power d.positive],
      by linarith only [tiny, mul_pos power c.positive]⟩
  rcases lt_trichotomy i j with lt | e | gt
  · exact (separation pos hi hj lt close diff).elim
  · exact e
  exact (separation pos hj hi gt back (by rwa [abs_sub_comm])).elim

end Prefixes
end ConjectureLab.Collatz
