module

public import ConjectureLab.CollatzSpectrumPointwise
public import ConjectureLab.CollatzDualSeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An initial run of odd steps keeps all finite partners to the right
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem run_image (r : 2^k ∣ n+1) :
    orbit grow k n + 2^k = 3^k*(n+1) := by
  have a := restore k n
  rw [oddSteps_run r] at a
  rw [a,← shortcut_odd_run r,mul_add,mul_one]

theorem run_block (r : 2^(k+1) ∣ n+1) (e : orbit grow k (2^k*n) = orbit grow k y) :
    n*2^k ≤ y ∧ y < (n+1)*2^k := by
  have b : 2^k ∣ n+1 := (Nat.pow_dvd_pow 2 (Nat.le_succ k)).trans r
  have p : 0 < n := by
    have := Nat.le_of_dvd (Nat.succ_pos n) r
    rw [pow_succ] at this
    have := Nat.two_pow_pos k
    omega
  have odd : ¬2 ∣ orbit shortcut k n := by
    have g := shortcut_odd_run b
    obtain ⟨j,h⟩ := r
    rw [h,pow_succ] at g
    have d : orbit shortcut k n+1 = 2*(3^k*j) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      rw [g]
      ring
    omega
  have f := restore k n
  rw [oddSteps_run b] at f
  have py := (show Same (2^k*n) y from ⟨_,e⟩).pos (by positivity)
  rw [grow_scale,f,← mul_assoc,← pow_add] at e
  have u := path_to_odd py e.symm odd
  obtain ⟨lo,hi⟩ := meeting_odd_run_bounds b u.1.symm
  rw [u.2] at lo hi
  rw [mul_left_comm] at hi
  have l := Nat.lt_of_mul_lt_mul_left lo
  rw [mul_comm (2^k)] at hi
  exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp (by omega),
    Nat.lt_of_mul_lt_mul_left hi⟩

theorem empty_left (r : 2^(k+1) ∣ n+1) : count n n k = 0 := by
  rw [count,card_eq_zero]
  refine eq_empty_of_forall_notMem fun y a => ?_
  obtain ⟨lt,e⟩ := mem_checked.mp a
  exact lt.not_ge (run_block r e).1

end
end ConjectureLab.Collatz.Spectrum
