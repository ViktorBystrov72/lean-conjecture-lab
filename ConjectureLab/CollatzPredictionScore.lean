module

public import ConjectureLab.CollatzPredictionFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A quadratic score for a block of ternary digits

For prefix depth k, a predictor assigns one real number to each of
the possible extensions by m digits. Its score pays twice the number
assigned to the observed extension and charges all squared entries.
Averaging a predictor over inverse paths gains their exact variance.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {k m n : ℕ} {p : ℕ → ℝ}

def score (k m : ℕ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  2*p x - cell k m (fun y => (p y)^2) x

theorem score_bound (k m : ℕ) (p : ℕ → ℝ) (x : ℕ) : score k m p x ≤ 1 := by
  have h : (p (x + 3^k*0))^2 ≤ cell k m (fun y => (p y)^2) x :=
    single_le_sum (f := fun i => (p (x+3^k*i))^2) (fun i _ => sq_nonneg _)
      (mem_range.mpr (Nat.pow_pos (by decide)))
  rw [Nat.mul_zero,Nat.add_zero] at h
  unfold score
  linarith only [h,sq_nonneg (p x-1)]

/-- Squared error over the whole block for one fixed inverse word. -/
def loss (k m : ℕ) (p : ℕ → ℝ) (x : ℕ) (w : Word n) : ℝ :=
  ∑ j ∈ range (3^m),
    (p (endpt w (x+3^(k+n)*j)) - walk n p (x+3^(k+n)*j))^2

def variance (k m n : ℕ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  avg n (loss k m p x)

theorem loss_nonneg (k m : ℕ) (p : ℕ → ℝ) (x : ℕ) (w : Word n) :
    0 ≤ loss k m p x w := sum_nonneg fun _ _ => sq_nonneg _

theorem var_nonneg (k m n : ℕ) (p : ℕ → ℝ) (x : ℕ) : 0 ≤ variance k m n p x :=
  avg_nonneg (loss_nonneg _ _ _ _)

theorem loss_le (x j : ℕ) (w : Word n) (p : ℕ → ℝ) (hj : j < 3^m) :
    (p (endpt w (x+3^(k+n)*j)) - walk n p (x+3^(k+n)*j))^2 ≤ loss k m p x w :=
  single_le_sum (f := fun i => (p (endpt w (x+3^(k+n)*i))-walk n p (x+3^(k+n)*i))^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hj)

private theorem centered (f : Word n → ℝ) :
    avg n (fun w => (f w - avg n f)^2) =
      avg n (fun w => (f w)^2) - (avg n f)^2 := by
  have eq (w : Word n) : (f w-avg n f)^2 =
      (f w)^2 - (2*avg n f)*f w + (avg n f)^2 := by ring
  simp_rw [eq]
  rw [avg_add,avg_sub,avg_mul,avg_const]
  ring

theorem variance_id (k m n : ℕ) (p : ℕ → ℝ) (x : ℕ) :
    variance k m n p x = cell (k+n) m (walk n (fun y => (p y)^2)) x -
      cell (k+n) m (fun y => (walk n p y)^2) x := by
  unfold variance loss cell
  rw [avg_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  exact centered (fun w => p (endpt w (x+3^(k+n)*j)))

theorem score_pull (hp : Local (k+m) p) (hk : 3 ≤ k) (n x : ℕ) :
    score (k+n) m (walk n p) x = walk n (score k m p) x + variance k m n p x := by
  rw [variance_id,walk_cell hp.square n x hk]
  have eq : walk n (score k m p) x = 2*walk n p x -
      walk n (cell k m (fun y => (p y)^2)) x := by
    unfold walk score
    rw [avg_sub,avg_mul]
  rw [eq,score]
  ring

end
end Routing
end ConjectureLab.Collatz
