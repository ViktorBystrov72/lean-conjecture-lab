module

public import ConjectureLab.CollatzLinearScanEmpty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An upper bound along a path that stays above its start

The normalized restored image picks up a factor
1 + 1/(3y) at an odd state y. Before any descent below
the start x the product is bounded by exp(d/(3x)).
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

theorem one_step (px : 0 < x) (h : x ≤ y) :
    3*(y:ℝ)+1 ≤ (3*y)*exp (1/(3*x)) := by
  have p : (0:ℝ) < x := by positivity
  have r := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(3*(x:ℝ))))
    (by positivity : (0:ℝ) ≤ 3*y)
  have a : (1:ℝ) ≤ 3*y * (1/(3*x)) := by
    rw [← mul_div_assoc,mul_one,one_le_div (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)
  linarith only [r,a]

theorem image_step (px : 0 < x) (h : ∀ i, x ≤ orbit shortcut i x) (d : ℕ) :
    (orbit grow (d+1) x:ℝ) ≤ 3*(orbit grow d x:ℝ)*exp (1/(3*x)) := by
  obtain ⟨t,y,r⟩ := Savings.read_exists px d
  have b : x ≤ y := (h t).trans_eq (Frontier.path_to_odd px r.1 r.2).1
  have g : orbit grow (d+1) x = 2^t*(3*y+1) := by
    rw [grow_add d 1,r.1,grow_scale]
    have := r.2
    rw [show orbit grow 1 y = 3*y+1 from grow_odd (by omega)]
  rw [g,r.1]
  push_cast
  exact (mul_le_mul_of_nonneg_left (one_step px b)
    (by positivity : (0:ℝ) ≤ 2^t)).trans_eq (by ring)

theorem image_bound (px : 0 < x) (h : ∀ i, x ≤ orbit shortcut i x) (d : ℕ) :
    (orbit grow d x:ℝ) ≤ 3^d*x*exp (d/(3*(x:ℝ))) := by
  induction d with
  | zero => simp [orbit]
  | succ d ih =>
    refine (image_step px h d).trans ?_
    rw [Nat.cast_add_one,add_div,exp_add,pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3))
      (exp_pos _).le).trans_eq (by ring)

end
end LinearScan
end ConjectureLab.Collatz
