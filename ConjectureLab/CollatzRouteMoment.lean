module

public import ConjectureLab.CollatzRouteTickets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A decaying moment for the first readout
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

variable {z : ℝ}

theorem marks_cons (e : ℤ) (u : List ℤ) :
    marks (e::u) = (if e = 0 then 0 else 1) + marks u := by
  by_cases h : e = 0 <;> simp [marks,h,add_comm]

theorem one_letter (hz : 0 ≤ z) :
    (∑ e ∈ alphabet, z^(if e = 0 then 0 else 1 : ℕ)) ≤ 1+2^166*z := by
  calc
    _ ≤ ∑ e ∈ alphabet, ((if (0:ℤ) = e then (1:ℝ) else 0) + z) := by
      apply sum_le_sum
      intro e _
      by_cases h : e = 0
      · simp [h,hz]
      simp [h,Ne.symm h]
    _ = 1+(#alphabet:ℝ)*z := by
      rw [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul]
      simp only [zero_letter,↓reduceIte]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast alphabet_size) hz) _

theorem weighted_words (hz : 0 ≤ z) (t : ℕ) :
    (∑ e ∈ words alphabet t, z^marks e) ≤ (1+2^166*z)^t := by
  induction t with
  | zero => simp [words,marks]
  | succ t ih =>
    rw [sum_cons,pow_succ']
    simp only [marks_cons,pow_add,← mul_sum,← sum_mul]
    exact mul_le_mul (one_letter hz) ih (sum_nonneg fun _ _ => by positivity) (by positivity)

theorem initial_moment (g : x ∈ active b n) (hz : 0 ≤ z)
    (q : k ≤ n) (d : fits (height n x) k) :
    (𝔼 w ∈ flips k, z^hits n x (first n x w)) ≤
      164*(256*(3/4:ℝ)^readout (height n x))*(1+2^166*z)^readout (height n x) := by
  let h := height n x
  let t := readout h
  let f (j : ℕ) (v u : List Bool) : ℝ :=
    if skip h (u++v) = j then z^hits n x (u++v) else 0
  unfold first
  rw [split_first d (fun w => z^hits n x w)]
  calc
    _ = ∑ j ∈ starts h k, 𝔼 v ∈ flips t, 𝔼 u ∈ flips j, f j v u := by
      apply sum_congr rfl
      intro j _
      rw [average_append,expect_comm]
    _ ≤ _ := by
      rw [← expect_sum_comm]
      apply expect_le (has_flips _)
      intro v hv
      apply (collect g hz (mem_flips.mp hv) q).trans
      rw [mem_flips.mp hv]
      exact mul_le_mul_of_nonneg_left (weighted_words hz _) (by positivity)

end
end ConjectureLab.Collatz.Route
