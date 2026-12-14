module

public import ConjectureLab.CollatzHarmonicPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A shell bound independent of depth

Separate the labels at time 5k by their odd count. Summing
the image sizes up to 3k costs a geometric series. Above that
threshold every start carries at least twice the threshold
weight in the binary parity sum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {s : Finset ℕ}

theorem shell_count (a : ∀ x ∈ s, Eligible x) (l : ∀ x ∈ s, 32^k ≤ x)
    (h : ∀ x ∈ s, x < 32^(k+1)) : 8^k*s.card ≤ 64*243^k := by
  let t := 5*k
  let p (x : ℕ) := oddSteps t x ≤ 3*k
  have b (x) (hx : x ∈ s) : x < 2^t*32 := by
    unfold t
    rw [pow_mul]
    exact (h _ hx).trans_eq (pow_succ 32 k)
  have f (x) (hx : x ∈ s) : 2^t ≤ x := by
    unfold t
    rw [pow_mul]
    exact l _ hx
  have low := low_labels (k := 3*k) (s := s.filter p) (fun _ hx => a _ (mem_filter.mp hx).1)
    (fun _ hx => f _ (mem_filter.mp hx).1) (fun _ hx => b _ (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)
  have high : 2^(3*k+1)*(s.filter fun x => ¬p x).card ≤ 3^t*32 := by
    rw [← parity_weight_blocks]
    calc
      _ = ∑ _x ∈ s.filter (fun x => ¬p x), 2^(3*k+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ s.filter (fun x => ¬p x), 2^oddSteps t x := by
        exact sum_le_sum fun x hx => Nat.pow_le_pow_right (by decide)
          (Nat.lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset fun _ hx => mem_range.mpr (b _ (mem_filter.mp hx).1)
  have low' := Nat.mul_le_mul_left (2^(3*k)) low
  rw [mul_left_comm,← mul_pow,pow_mul,pow_mul] at low'
  unfold t at high
  rw [pow_succ,pow_mul,pow_mul] at high
  change 8^k*(s.filter p).card ≤ 48*216^k at low'
  change 8^k*2*(s.filter fun x => ¬p x).card ≤ 243^k*32 at high
  rw [mul_right_comm (8^k) 2] at high
  rw [← card_filter_add_card_filter_not (s := s) p,Nat.mul_add]
  have le := Nat.pow_le_pow_left (show 216 ≤ 243 by decide) k
  omega

theorem shell_charge (a : ∀ x ∈ s, Eligible x) (l : ∀ x ∈ s, 32^k ≤ x)
    (h : ∀ x ∈ s, x < 32^(k+1)) :
    ∑ x ∈ s, (1:ℝ)/x ≤ 64*(243/256:ℝ)^k := by
  have c : (8:ℝ)^k*s.card ≤ 64*243^k := by exact_mod_cast shell_count a l h
  calc
    _ ≤ ∑ _x ∈ s, (1:ℝ)/32^k := by
      exact sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l x hx)
    _ = (s.card:ℝ)/32^k := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
        show (256:ℝ) = 32*8 by norm_num,mul_pow]
      exact (show (s.card:ℝ)*(32^k*8^k) = 8^k*s.card*32^k by ring).trans_le
        (mul_le_mul_of_nonneg_right c (by positivity))

end
end OddMass
end ConjectureLab.Collatz
