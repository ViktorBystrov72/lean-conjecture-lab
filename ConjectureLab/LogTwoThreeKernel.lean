module

public import ConjectureLab.LogTwoThreePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A Laurent polynomial small on the full interval [8,12]

The four polynomial certificates use the nonnegative monomials
(x-a)^i (a+1-x)^(10-i). All coefficients and identities are exact.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree

noncomputable def kernel (x : ℝ) : ℝ :=
  term 0 5 5 x +
  term 0 4 366 x +
  term 0 3 12021 x +
  term 0 2 233284 x +
  term 0 1 2962248 x +
  term 0 0 25716960 x +
  term 1 0 2147034 x +
  term 2 0 122551 x +
  term 3 0 4577 x +
  term 4 0 101 x +
  term 5 0 1 x

theorem kernel_series : Series 5 kernel := by
  unfold kernel
  repeat' first | apply Series.add | exact Series.mono _ _ _ (by decide)

private noncomputable def poly (x : ℝ) : ℝ :=
  (x-8)^2 * (x-9)^3 * (x-10) * (x-12)^4

theorem kernel_factor {x : ℝ} (hx : x ≠ 0) :
    kernel x = -((x-8)^2 * (x-9)^3 * (x-10) * (x-12)^4)/x^5 := by
  unfold kernel term
  push_cast
  field_simp
  ring

theorem kernel_eval : kernel (-8) = 110542500 := by
  rw [kernel_factor (by norm_num)]
  norm_num

theorem kernel_ne {x : ℝ} (lo : 8 < x) (hi : x < 9) : kernel x ≠ 0 := by
  rw [kernel_factor (by linarith)]
  have a : x-8 ≠ 0 := by linarith
  have b : x-9 ≠ 0 := by linarith
  have c : x-10 ≠ 0 := by linarith
  have d : x-12 ≠ 0 := by linarith
  have e : x ≠ 0 := by linarith
  exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

set_option maxHeartbeats 1200000 in
private theorem bound_8 {x : ℝ} (lo : 8 ≤ x) (hi : x ≤ 9) :
    1500 * |poly x| ≤ x^5 := by
  have u : 0 ≤ x-8 := by linarith
  have v : 0 ≤ 9-x := by linarith
  have sg : 0 ≤ poly x := by
    rw [show poly x = (x-8)^2 * (9-x)^3 * (10-x) * (12-x)^4 by unfold poly; ring]
    have h : 0 ≤ 10-x := by linarith
    have g : 0 ≤ 12-x := by linarith
    positivity
  rw [abs_of_nonneg sg, ← sub_nonneg]
  rw [show x^5 - 1500 * poly x =
        32768 * (9-x)^10 +
        348160 * (x-8) * (9-x)^9 +
        896000 * (x-8)^2 * (9-x)^8 +
        2023040 * (x-8)^3 * (9-x)^7 +
        5005480 * (x-8)^4 * (9-x)^6 +
        8546417 * (x-8)^5 * (9-x)^5 +
        8952165 * (x-8)^6 * (9-x)^4 +
        5840910 * (x-8)^7 * (9-x)^3 +
        2369250 * (x-8)^8 * (9-x)^2 +
        557685 * (x-8)^9 * (9-x) +
        59049 * (x-8)^10 by
    unfold poly
    ring]
  positivity

set_option maxHeartbeats 1200000 in
private theorem bound_9 {x : ℝ} (lo : 9 ≤ x) (hi : x ≤ 10) :
    1500 * |poly x| ≤ x^5 := by
  have u : 0 ≤ x-9 := by linarith
  have v : 0 ≤ 10-x := by linarith
  have sg : 0 ≤ -poly x := by
    rw [show -poly x = (x-8)^2 * (x-9)^3 * (10-x) * (12-x)^4 by unfold poly; ring]
    have h : 0 ≤ x-8 := by linarith
    have g : 0 ≤ 12-x := by linarith
    positivity
  rw [abs_of_nonpos (neg_nonneg.mp sg), ← sub_nonneg]
  rw [show x^5 - 1500 * (-poly x) =
        59049 * (10-x)^10 +
        623295 * (x-9) * (10-x)^9 +
        2959740 * (x-9)^2 * (10-x)^8 +
        8204490 * (x-9)^3 * (10-x)^7 +
        14555745 * (x-9)^4 * (10-x)^6 +
        17333299 * (x-9)^5 * (10-x)^5 +
        14337050 * (x-9)^6 * (10-x)^4 +
        8383000 * (x-9)^7 * (10-x)^3 +
        3388000 * (x-9)^8 * (10-x)^2 +
        854000 * (x-9)^9 * (10-x) +
        100000 * (x-9)^10 by
    unfold poly
    ring]
  positivity

set_option maxHeartbeats 1200000 in
private theorem bound_10 {x : ℝ} (lo : 10 ≤ x) (hi : x ≤ 11) :
    1500 * |poly x| ≤ x^5 := by
  have u : 0 ≤ x-10 := by linarith
  have v : 0 ≤ 11-x := by linarith
  have sg : 0 ≤ poly x := by
    unfold poly
    have h : 0 ≤ x-9 := by linarith
    have g : 0 ≤ x-10 := by linarith
    positivity
  rw [abs_of_nonneg sg, ← sub_nonneg]
  rw [show x^5 - 1500 * poly x =
        100000 * (11-x)^10 +
        954000 * (x-10) * (11-x)^9 +
        3904000 * (x-10)^2 * (11-x)^8 +
        8913000 * (x-10)^3 * (11-x)^7 +
        12431050 * (x-10)^4 * (11-x)^6 +
        11063301 * (x-10)^5 * (11-x)^5 +
        6633755 * (x-10)^6 * (11-x)^4 +
        3042510 * (x-10)^7 * (11-x)^3 +
        1216760 * (x-10)^8 * (11-x)^2 +
        367305 * (x-10)^9 * (11-x) +
        53051 * (x-10)^10 by
    unfold poly
    ring]
  positivity

set_option maxHeartbeats 1200000 in
private theorem bound_11 {x : ℝ} (lo : 11 ≤ x) (hi : x ≤ 12) :
    1500 * |poly x| ≤ x^5 := by
  have u : 0 ≤ x-11 := by linarith
  have v : 0 ≤ 12-x := by linarith
  have sg : 0 ≤ poly x := by
    unfold poly
    have h : 0 ≤ x-9 := by linarith
    have g : 0 ≤ x-10 := by linarith
    positivity
  rw [abs_of_nonneg sg, ← sub_nonneg]
  rw [show x^5 - 1500 * poly x =
        53051 * (12-x)^10 +
        693715 * (x-11) * (12-x)^9 +
        4154450 * (x-11)^2 * (12-x)^8 +
        14462690 * (x-11)^3 * (12-x)^7 +
        31738135 * (x-11)^4 * (12-x)^6 +
        45395783 * (x-11)^5 * (12-x)^5 +
        42723420 * (x-11)^6 * (12-x)^4 +
        26264160 * (x-11)^7 * (12-x)^3 +
        10281600 * (x-11)^8 * (12-x)^2 +
        2384640 * (x-11)^9 * (12-x) +
        248832 * (x-11)^10 by
    unfold poly
    ring]
  positivity

theorem kernel_bound {x : ℝ} (lo : 8 ≤ x) (hi : x ≤ 12) :
    |kernel x| ≤ 1/1500 := by
  have xp : 0 < x := by linarith
  rw [kernel_factor xp.ne', abs_div, abs_neg, abs_of_pos (by positivity : 0 < x^5),
    div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  rcases le_total x 9 with h | h
  · exact bound_8 lo h
  rcases le_total x 10 with j | j
  · exact bound_9 h j
  rcases le_total x 11 with k | k
  · exact bound_10 j k
  exact bound_11 k hi

end LogTwoThree
end ConjectureLab
