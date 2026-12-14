module

public import ConjectureLab.CollatzLinearScanShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact first difference on a cycle

The decrease in stock equals one third of the next
reciprocal sum on the cycle. Monotonicity of that sum
will give estimates in both time directions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

theorem retained_odd (e : x%2 ≠ 0) (d : ℕ) :
    retained d (shortcut x) - retained (d+1) x = weight (d+1) x / 3 := by
  have a : 2^1*shortcut x = 3*x+1 := by simp [shortcut,e]; omega
  have b : grow x = 2^1*shortcut x := by rw [a,grow_odd (by omega)]
  have c : (2:ℝ)*shortcut x = 3*x+1 := by exact_mod_cast a
  rw [retained,retained,weight_eq,weight_eq,orbit,b,grow_scale,pow_succ]
  push_cast
  have g : (shortcut x:ℝ) = (3*x+1)/2 := by linarith only [c]
  set z := (↑(orbit grow d (shortcut x)) : ℝ)
  rw [g]
  ring

theorem stock_step (h : Lap n P) (d : ℕ) :
    stock n P d - stock n P (d+1) = load n P (d+1) / 3 := by
  rw [← shift_odds h d,stock,load,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ hx => retained_odd (mem_filter.mp hx).2 d

theorem stock_zero (h : Lap n P) : stock n P 0 = oddSteps P n := by
  have a (x : ℕ) (hx : x ∈ odds n P) : retained 0 x = 1 := by
    have p := h.vertex_pos (mem_filter.mp hx).1
    rw [retained,weight_zero,mul_one_div,div_self (by positivity)]
  rw [stock,sum_congr rfl a,sum_const,nsmul_eq_mul,mul_one,odds_card h]

theorem load_nonneg (n P d : ℕ) : 0 ≤ load n P d := by
  exact sum_nonneg fun _ _ => weight_nonneg _ _

theorem load_anti (h : Lap n P) : Antitone (load n P) :=
  fun _ _ l => sum_le_sum fun _ hx =>
    (weight_strict (h.vertex_pos (mem_filter.mp hx).1)).antitone l

theorem load_sum (h : Lap n P) (d j : ℕ) :
    stock n P d - stock n P (d+j) = ∑ i ∈ range j, load n P (d+i+1)/3 := by
  simp_rw [← stock_step h,add_assoc d]
  simpa only [Nat.add_zero] using (sum_range_sub' (fun i => stock n P (d+i)) j).symm

end
end LinearScan
end ConjectureLab.Collatz
