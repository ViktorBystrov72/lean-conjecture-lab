module

public import ConjectureLab.CollatzLinearRouteJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic separation of possible zero runs
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
open LogTwoThree

def shift (p i : ℕ) : ℝ := p*log 2-i*log 27

theorem coarse (hi : i ≤ j) (ht : t ≤ p) (e : i ≠ j ∨ p ≠ t) :
    1/2 ≤ |shift t j-shift p i| := by
  have v := Digits.low_two
  have u := v.trans (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 27))
  have a := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (Nat.cast_le.mpr ht : (t:ℝ) ≤ p))
  have g := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (Nat.cast_le.mpr hi : (i:ℝ) ≤ j))
  have k : (1:ℝ)+i+t ≤ j+p := by exact_mod_cast (by omega : 1+i+t ≤ j+p)
  apply le_trans _ (neg_le_abs _)
  unfold shift
  linarith only [a,g,k]

theorem shift_gap (hi : i ≤ j) (ht : t ≤ 2^(h+8)) (e : i ≠ j ∨ p ≠ t) :
    1 ≤ 2^(15*h+124)*|shift t j-shift p i| := by
  rcases le_or_gt t p with q|q
  · have g := coarse hi q e
    have v : (2:ℝ) ≤ 2^(15*h+124) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by omega : 1 ≤ 15*h+124)
    exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul v g (by norm_num) (by positivity))
  have b := uniform_bound (Nat.sub_pos_of_lt q) (3*(j-i))
  have c : diff (t-p) (3*(j-i)) = shift t j-shift p i := by
    rw [diff,shift,shift,Nat.cast_sub q.le,Nat.cast_mul,Nat.cast_sub hi,
      show log 27 = 3*log 3 by rw [show (27:ℝ) = 3^3 by norm_num,log_pow]; norm_num]
    push_cast
    ring
  rw [c] at b
  apply le_trans b
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have s : ((t-p:ℕ):ℝ) ≤ 2^(h+8) := by exact_mod_cast (Nat.sub_le t p).trans ht
  calc
    _ ≤ 16*((2:ℝ)^(h+8))^15 := by gcongr
    _ = 2^(15*h+124) := by
      rw [← pow_mul,show (16:ℝ) = 2^4 by norm_num,← pow_add]
      congr 1
      omega

theorem shift_distinct (hp : p ≤ 2^(h+8)) (ht : t ≤ 2^(h+8))
    (e : i ≠ j ∨ p ≠ t) : 1 ≤ 2^(15*h+124)*|shift t j-shift p i| := by
  rcases le_total i j with q|q
  · exact shift_gap q ht e
  rw [abs_sub_comm]
  exact shift_gap q hp (by omega)

end
end ConjectureLab.Collatz.LinearRoute
