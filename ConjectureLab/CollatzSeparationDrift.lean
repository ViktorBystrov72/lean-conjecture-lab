module

public import ConjectureLab.CollatzMarkerExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two-sided approximation of the logarithmic drift

Allow a signed exponent of three when subtracting two readings.
Arbitrarily small positive errors follow from the smooth prefix
lemma. Multiples just below log three then give negative errors.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p q u v n : ℕ} {a b : ℤ} {ε : ℝ}

def drift (p : ℕ) (u : ℤ) : ℝ := p*Real.log 2 - u*Real.log 3

theorem drift_sub (le : q ≤ p) (a b : ℤ) :
    drift (p-q) (a-b) = drift p a - drift q b := by
  unfold drift
  rw [Nat.cast_sub le, Int.cast_sub]
  ring

theorem log_form (p u : ℕ) :
    drift p u = Real.log ((2:ℝ)^p/3^u) := by
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  simp [drift]

theorem above_iff : 0 < drift p u ↔ 3^u < 2^p := by
  rw [log_form,Real.log_pos_iff (by positivity),lt_div_iff₀ (by positivity),one_mul]
  norm_cast

theorem compare_iff :
    drift p u < drift q v ↔ 2^p * 3^v < 2^q * 3^u := by
  rw [log_form,log_form,Real.log_lt_log_iff (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem nonzero (hp : 0 < p) (v : ℕ) : drift p v ≠ 0 := by
  intro e
  have h := (Real.log_eq_zero (x := (2:ℝ)^p /3^v)).mp (by rw [← log_form]; exact e)
  have pos : (0:ℝ) < 2^p/3^v := by positivity
  have eq : (2:ℝ)^p/3^v = 1 := by rcases h with h|h|h <;> linarith
  rw [div_eq_iff (by positivity),one_mul] at eq
  exact powers_ne hp _ (by exact_mod_cast eq.symm)

theorem small_positive (he : 0 < ε) : ∃ p u : ℕ, 0 < p ∧ 0 < drift p u ∧ drift p u < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' := (div_lt_iff₀ he).mp hn
  obtain ⟨p,u,h⟩ := near_exists n
  refine ⟨p,u,h.long,above_iff.mpr h.1,?_⟩
  have g : 3*(n:ℝ)*2^p ≤ (3*n+1)*3^u := by exact_mod_cast h.2
  rw [log_form]
  have l := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^p/3^u)
  apply lt_of_le_of_lt l
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
  have pn : (0:ℝ) < n := lt_trans (by positivity) hn
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 3*n by positivity)
  have b := mul_lt_mul_of_pos_right hn' (show (0:ℝ)<3^u by positivity)
  nlinarith only [g,b,show (0:ℝ) < 3^u by positivity]

theorem small_negative (he : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∃ v : ℤ, -ε < drift q v ∧ drift q v < 0 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨p,u,hp,h,small⟩ := small_positive (lt_min he h3)
  let b := Real.log 3 / drift p u
  let k := ⌊b⌋₊
  have kb : (k:ℝ) ≤ b := Nat.floor_le (by unfold b; positivity)
  have bk : b < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have pk : 0 < k := Nat.floor_pos.mpr ((one_le_div h).mpr (lt_min_iff.mp small).2.le)
  have wide := (le_div_iff₀ h).mp kb
  have near := (div_lt_iff₀ h).mp bk
  have eq : drift (k*p) (↑(k*u+1)) = k*drift p u - Real.log 3 := by
    unfold drift
    push_cast
    ring
  refine ⟨k*p,Nat.mul_pos pk hp,↑(k*u+1),?_,lt_of_le_of_ne ?_ (nonzero (Nat.mul_pos pk hp) _)⟩
  · rw [eq]
    linarith only [near,(lt_min_iff.mp small).1]
  · rw [eq]
    linarith only [wide]


end
end Separation
end ConjectureLab.Collatz
