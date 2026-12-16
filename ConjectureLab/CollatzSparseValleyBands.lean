module

public import ConjectureLab.CollatzSparseValleyCompact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A separate period bound for each binary length

In a binary block we know an upper bound on the bit length
and a lower bound on the minimum. Together they bound both
the odd count and the small positive logarithmic gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements LogTwoThree

section

variable {d i j k n x z p t b m : ℕ}

def geometricCap (n k : ℕ) :=
  (29*n*46^k-29*n*29^k)/(17*29^k)

theorem Path.geometric_cap (path : Path i d x t) (px : 0 < x) (size : x < 2^n)
    (few : i ≤ k) : oddSteps t x ≤ geometricCap n k := by
  have a := (path.geometric px size).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 46/29) few)
    (by positivity : (0:ℝ) ≤ 29*n))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at a
  have h : (17*oddSteps t x+29*n)*29^k ≤ 29*n*46^k := by exact_mod_cast a
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 17*29^k)).mpr
  apply Nat.le_sub_of_add_le
  linarith only [h]

def bandOdds (k b n : ℕ) :=
  let raw := 2^b*n-n
  if k ≤ 2*b then min raw (geometricCap n k) else raw

theorem RunBound.band_odds (f : RunBound k b) (path : Path i d x t)
    (px : 0 < x) (size : x < 2^n) (few : i ≤ k) :
    oddSteps t x ≤ bandOdds k b n := by
  have h := Nat.le_sub_of_add_le (f path px size few)
  unfold bandOdds
  split
  · exact le_min h (path.geometric_cap px size few)
  exact h

theorem Minimum.scaled_time (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (pos : 0 < m) (low : m ≤ z) :
    29*m*p < 46*m*oddSteps p z+42*k := by
  have h := e.log_charge few
  rw [abs_of_pos e.positive_diff] at h
  have gm := (mul_le_mul_of_nonneg_right (by exact_mod_cast low : (m:ℝ) ≤ z)
    e.positive_diff.le).trans h
  have gt := (div_lt_iff₀ HeightGrid.log_two_pos).mp gamma_fine
  have dm := mul_le_mul_of_nonneg_left gt.le
    (by positivity : (0:ℝ) ≤ (m:ℝ)*oddSteps p z)
  have gl := mul_lt_mul_of_pos_right
    (show (29:ℝ) < 42*Real.log 2 by linarith only [Real.log_two_gt_d9])
    (mul_pos (show (0:ℝ)<m by positivity) e.positive_diff)
  have u := mul_le_mul_of_nonneg_right gm HeightGrid.log_two_pos.le
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  apply lt_of_mul_lt_mul_right _ HeightGrid.log_two_pos.le
  unfold diff at gl u
  linarith only [dm,gl,u]

def bandPeriod (k b j : ℕ) :=
  let m := 2^j
  let D := bandOdds k b (j+1)
  max 2 (min (runLimit b) ((46*m*D+42*k-1)/(29*m)+1))

theorem bandPeriod_gt (k b j : ℕ) : 1 < bandPeriod k b j :=
  lt_of_lt_of_le (by decide : 1<2) (le_max_left _ _)

theorem bandPeriod_le (k b j : ℕ) : bandPeriod k b j ≤ runLimit b :=
  max_le (runLimit_gt b) (min_le_left _ _)

theorem Minimum.band_period (e : Minimum z p) (f : RunBound k b)
    (few : ABC.valleys p z ≤ k) (lo : 2^j ≤ z) (hi : z < 2^(j+1)) :
    p < bandPeriod k b j := by
  obtain ⟨d,path⟩ := Path.of_word z p
  have r := f.band_odds path e.pos hi (e.pairs.le.trans few)
  have h := (e.scaled_time few (Nat.two_pow_pos _) lo).trans_le
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ r) _)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply lt_min (e.run_limit f few)
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le (by positivity : 0<29*2^j)).mpr
  rw [Nat.mul_comm p]
  exact Nat.le_sub_of_add_le h

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
