module

public import ConjectureLab.CollatzMixedLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# First and second moments of partial sums

Include the empty path and all positive depths through n. Average
over n+1 ternary digits, giving the same result as n digits at
positive n. This convention includes the initial constant term.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def sectionSum (n y : ℕ) : ℝ := 1 + ∑ i ∈ range n, best y (i+1)

def first (n : ℕ) := expect (n+1) (sectionSum n)

def second (n : ℕ) := expect (n+1) fun y => sectionSum n y ^ 2

theorem section_eq (n y : ℕ) :
    sectionSum n y = ∑ i ∈ range (n+1), best y i := by
  rw [sectionSum,sum_range_succ',best_zero,add_comm]

theorem section_next (n y : ℕ) :
    sectionSum (n+1) y = sectionSum n y + best y (n+1) := by
  rw [sectionSum,sum_range_succ,sectionSum,add_assoc]

theorem section_converges (u : ¬3 ∣ y) :
    Tendsto (fun n => sectionSum n y) atTop (nhds (total y)) := by
  simp_rw [section_eq]
  exact (converges u).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem section_reads (n : ℕ) : Reads n (sectionSum n) := by
  intro x y u v h
  rw [section_eq,section_eq]
  exact sum_congr rfl fun i e => same_depth (Nat.le_of_lt_succ (mem_range.mp e)) u v h

theorem first_full (pn : 0 < n) : first n = expect n (sectionSum n) :=
  (section_reads n).same pn (Nat.le_succ _)

theorem second_full (pn : 0 < n) : second n = expect n (fun y => sectionSum n y ^ 2) :=
  Reads.same pn (fun _ _ u v h => congrArg (· ^ 2) (section_reads n _ _ u v h)) (Nat.le_succ _)

theorem first_eq (n : ℕ) : first n = 2/3 + ∑ i ∈ range n, mean (i+1) := by
  have cons : expect (n+1) (fun _ => 1) = 2/3 := by
    rw [Reads.same (by decide : 0 < 1) (f := fun _ => 1) (by intro x y u v h; rfl)
      (Nat.succ_pos n)]
    rw [expect,show units 1 = {1,2} by unfold units; decide +kernel]
    norm_num
  rw [first,show sectionSum n = fun y => 1 + ∑ i ∈ range n, best y (i+1) from rfl,
    expect_add (n+1) (fun _ => 1),cons,expect_sum (n+1) (range n) (fun i y => best y (i+1))]
  exact congrArg (2/3 + ·) (sum_congr rfl fun i a =>
    slope_mean (Nat.succ_pos i) (Nat.succ_le_succ (mem_range.mp a).le))

theorem first_converges :
    Tendsto first atTop (nhds (2/3 + ∑' i, mean (i+1))) := by
  have h := ((summable_nat_add_iff 1).mpr mean_summable).hasSum.tendsto_sum_nat
  exact (h.const_add (2/3)).congr' (Eventually.of_forall fun i => (first_eq i).symm)

def cross (n : ℕ) := ∑ i ∈ range n, pair (i+1) (n-i)

theorem with_last (n : ℕ) :
    expect (n+1) (fun y => sectionSum n y * best y (n+1)) = mean (n+1) + cross n := by
  simp only [sectionSum,add_mul,one_mul,sum_mul]
  rw [expect_add,slope_mean (Nat.succ_pos _) le_rfl,
    expect_sum (n+1) (range n) (fun i y => best y (i+1) * best y (n+1))]
  congr 1
  apply sum_congr rfl
  intro i a
  have e : n-i+(i+1) = n+1 := by have := mem_range.mp a; omega
  have b := pair_period (Nat.succ_pos i) e.le
  rwa [e] at b

theorem second_step (n : ℕ) :
    second (n+1) - second n = (square (n+1)+2*mean (n+1)) + 2*cross n := by
  have h : (fun y => sectionSum (n+1) y ^ 2) =
      fun y => sectionSum n y ^ 2 + (best y (n+1) ^ 2 +
        2 * (sectionSum n y * best y (n+1))) := by
    funext y
    rw [section_next]
    ring
  rw [second_full (Nat.succ_pos _),h,expect_add,expect_add,expect_scale,with_last,
    slope_square (Nat.succ_pos _) le_rfl, second]
  ring

end
end MixedSlopes
end ConjectureLab.Collatz
