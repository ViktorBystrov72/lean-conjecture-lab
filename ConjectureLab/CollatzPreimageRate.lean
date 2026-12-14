module

public import ConjectureLab.CollatzInverseOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzRightmost

/-!
# An inverse clock below two shortcuts per odd input for the largest preimage

A moving sum of three clocks absorbs the occasional single-bit
increase in the integer part of 419d/210. In three steps the
binary factor is at least 32, while the ternary factor is only 27.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

open Partners

variable {n d C : ℕ}

private def weight (d : ℕ) : ℕ :=
  2^clock d + 3*2^clock (d-1) + 9*2^clock (d-2)

private theorem weight_low (d : ℕ) : 2^clock d ≤ weight d := by unfold weight; omega

private theorem weight_high (d : ℕ) : weight d ≤ 13*2^clock d := by
  have le (i : ℕ) : 2^clock (d-i) ≤ 2^clock d :=
    Nat.pow_le_pow_right (by decide) (by unfold clock; omega)
  unfold weight
  have := le 1
  have := le 2
  omega

private theorem weight_step (hd : 2 ≤ d) (hc : 8 ≤ C) :
    3*(C*weight d)+2^clock (d+1) ≤ C*weight (d+1) := by
  have g : 32*2^clock (d-2) ≤ 2^clock (d+1) := by
    rw [show (32:ℕ) = 2^5 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold clock; omega)
  have t : 8*2^clock (d+1) ≤ C*2^clock (d+1) := Nat.mul_le_mul_right _ hc
  unfold weight
  rw [show d+1-2=d-1 by omega,Nat.add_sub_cancel]
  linarith only [Nat.mul_le_mul_left C g,t,Nat.zero_le (C*2^clock (d+1))]

private theorem lift_target (un : ¬3 ∣ orbit grow d n)
    (div : 2^clock d ∣ orbit grow d n)
    (inv : ∀ v : ℕ, ¬3 ∣ v → ∃ z, ¬3 ∣ z ∧
      Path (clock d) d z v ∧ 2^clock d*v ≤ 3^d*z + C*2^clock d) :
    orbit grow d n ≤ 3^d*rightmost d n + C*2^clock d := by
  obtain ⟨v,hv⟩ := div
  have unit : ¬3 ∣ v := fun h => un (hv.symm ▸ dvd_mul_of_dvd_right h (2^clock d))
  obtain ⟨z,_,p,err⟩ := inv v unit
  have eq : orbit grow d z = orbit grow d n := by
    have e := restore (clock d) z
    rwa [p.2,p.1,← hv] at e
  rw [hv]
  exact err.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_rightmost eq)) _)

/-- Simultaneously over all positive starts and all odd counts.
The constant is independent of both variables. -/
theorem preimage_rate :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ d,
      orbit grow d n ≤ 3^d*rightmost d n + K*2^clock d := by
  obtain ⟨D,C,_,inv⟩ := uniform_inverse
  let B := C+8+2*2^Cover.clock (D+3)
  have large : 8 ≤ B := by unfold B; omega
  have main (n : ℕ) (pos : 0 < n) (d : ℕ) :
      orbit grow d n ≤ 3^d*rightmost d n + B*weight d := by
    have early (i : ℕ) (le : i ≤ D+3) :
        orbit grow i n ≤ 3^i*rightmost i n + B*weight i := by
      have a : 2^Cover.clock i ≤ 2^Cover.clock (D+3) :=
        Nat.pow_le_pow_right (by decide) (by unfold Cover.clock; omega)
      have big : B ≤ B*weight i := Nat.le_mul_of_pos_right _
        ((Nat.two_pow_pos _).trans_le (weight_low i))
      have u := (uniform_error pos i).2
      unfold B at *
      omega
    induction d with
    | zero => exact early _ (by omega)
    | succ d ih =>
      by_cases le : d+1 ≤ D+3
      · exact early _ le
      by_cases div : 2^clock (d+1) ∣ orbit grow (d+1) n
      · have high := lift_target (unit_image pos d) div (inv (d+1) (by omega))
        exact high.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul
          (show C ≤ B by unfold B; omega) (weight_low _)))
      have e : orbit grow (d+1) n = grow (orbit grow d n) := grow_add d 1 n
      rw [e] at div ⊢
      have prev := (Nat.mul_pos (Nat.pow_pos (by decide)) pos).trans_le (grow_lower n d)
      have cost := last_bit prev div
      have more := Nat.mul_le_mul_left (3^d) (rightmost_next d n)
      have w := weight_step (show 2 ≤ d by omega) large
      rw [pow_succ 3 d]
      linarith only [cost,ih,more,w,Nat.zero_le (2^clock (d+1))]
  refine ⟨B*13,fun n hn d => (main n hn d).trans ?_⟩
  rw [mul_assoc B 13]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (weight_high d))

end
end Routing
end ConjectureLab.Collatz
