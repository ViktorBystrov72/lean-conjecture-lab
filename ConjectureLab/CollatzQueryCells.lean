module

public import ConjectureLab.CollatzQueryPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact distribution over ternary classes of the start

The discrepancy from a uniform split of a fibre is periodic in the
shortcut time from time zero, even though the size of the fibre grows.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Frontier

variable {k d y n h a : ℕ}

def cell (n a k d y : ℕ) :=
  ((fibre k d y).filter fun x => x%3^n = a%3^n).card

def discrepancy (n a k d y : ℕ) : ℤ := 3^n*(cell n a k d y:ℤ) - size k d y

def span (n d : ℕ) := period (n+d-1)

theorem tally_indicator (n a k d y : ℕ) : tally (indicator n a) k d y = cell n a k d y := by
  simp only [tally,indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one,cell]

theorem discrepancy_zero (a k d y : ℕ) : discrepancy 0 a k d y = 0 := by
  simp [discrepancy,cell,size,Nat.mod_one]

theorem discrepancy_succ (n a k d y : ℕ) :
    discrepancy (n+1) a k d y =
      3^n * tally (wave n a) k d y + discrepancy n a k d y := by
  have e : tally (wave n a) k d y =
      3 * tally (indicator (n+1) a) k d y - tally (indicator n a) k d y := by
    simp only [tally,wave,sum_sub_distrib,← mul_sum]
  rw [e,tally_indicator,tally_indicator,discrepancy,discrepancy,pow_succ]
  ring

theorem discrepancy_period (n a k d y : ℕ) :
    discrepancy n a (k+span n d) d y = discrepancy n a k d y := by
  induction n generalizing k with
  | zero => rw [discrepancy_zero,discrepancy_zero]
  | succ n ih =>
    have e : span (n+1) d = period (n+d) := by rw [span,show n+1+d-1=n+d by omega]
    rw [discrepancy_succ,discrepancy_succ n a k,e,wave_period n a d k y]
    by_cases l : n+d = 0
    · have z : n = 0 := by omega
      rw [z,discrepancy_zero,discrepancy_zero]
    have g : period (n+d) = span n d * 3 := by
      rw [span,← triple_period,Nat.sub_add_cancel (by omega : 1 ≤ n+d)]
    rw [g,show k+span n d*3=k+span n d+span n d+span n d by omega,ih,ih,ih]

theorem discrepancy_add (n a k d y j : ℕ) :
    discrepancy n a (k+span n d*j) d y = discrepancy n a k d y := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,← add_assoc,discrepancy_period,ih]

theorem discrepancy_mod (n a k d y : ℕ) :
    discrepancy n a k d y = discrepancy n a (k%span n d) d y := by
  conv_lhs => rw [← Nat.mod_add_div k (span n d)]
  exact discrepancy_add _ _ _ _ _ _

theorem cell_empty (z : size k d y = 0) (n a : ℕ) : cell n a k d y = 0 := by
  rw [cell,card_eq_zero.mp z,filter_empty,card_empty]

/-- A multiple of the span gives exactly the same number of sources in
each of the 3^n congruence classes, including multiples of three. -/
theorem equal_cells (p : 0 < d) (t : span n d ∣ k) (a y : ℕ) :
    3^n * cell n a k d y = size k d y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have h := discrepancy_mod n a k (d+1) y
  rw [Nat.mod_eq_zero_of_dvd t,discrepancy,discrepancy,cell_empty (zero_time d y),
    zero_time, Nat.cast_zero,mul_zero,sub_zero,sub_eq_zero] at h
  exact_mod_cast h

theorem clock_cells (p : 0 < d) (t : span n d ∣ k) (a : ℕ) :
    3^n * cell n a k d 4 = (fibre k d 4).card := equal_cells p t _ _

end ConjectureLab.Collatz.Census
