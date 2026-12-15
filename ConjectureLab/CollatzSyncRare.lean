module

public import ConjectureLab.CollatzSyncFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound for blocks with a high odd count at one of their starts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ}

theorem counts_mod (e : x ≡ y [MOD 2^t]) : oddSteps t x = oddSteps t y := by
  have d (z : ℕ) : oddSteps t z = oddSteps t (z%2^t) := by
    exact (congrArg (oddSteps t) (Nat.div_add_mod z (2^t))).symm.trans (oddSteps_affine _ _ _)
  exact (d x).trans ((congrArg _ (show x%2^t = y%2^t from e)).trans (d y).symm)

theorem rare_bits (n D : ℕ) : OnBits (100*n) (rare n D) := by
  intro x y e
  have h : Good n D x ↔ Good n D y := by
    unfold Good
    simp_rw [fun i => counts_mod (e.add_right i)]
  rw [rare,rare,h]

def score (t x : ℕ) := (2:ℝ)^oddSteps t x

theorem score_sum (t i : ℕ) :
    avg t (fun z => score t (z+i)) = (3:ℝ)^t / 2^t := by
  have h : OnBits t (score t) := fun _ _ e => congrArg ((2:ℝ)^·) (counts_mod e)
  have g : avg t (fun z => score t (z+i)) = avg t (score t) := by simpa using h.twist 0 i
  rw [g]
  have w := congrArg (fun a : ℕ => (a:ℝ)) (parity_weight_sum t)
  push_cast at w
  simp only [avg,score,w]

theorem score_point (n D x : ℕ) :
    (2:ℝ)^(61*n)*rare n D x ≤ ∑ i ∈ range (D+1), score (100*n) (x+i) := by
  have q (i : ℕ) (_ : i ∈ range (D+1)) : 0 ≤ score (100*n) (x+i) := by
    unfold score; positivity
  rw [rare]
  by_cases h : Good n D x
  · rw [no (not_not.mpr h),mul_zero]; exact sum_nonneg q
  rw [yes h,mul_one]
  unfold Good at h
  push Not at h
  obtain ⟨i,l,e⟩ := h
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) e.le).trans
    (single_le_sum q (mem_range.mpr (Nat.lt_succ_of_le l)))

end
end ConjectureLab.Collatz.Synchronization
