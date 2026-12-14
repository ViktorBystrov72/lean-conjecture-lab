module

public import ConjectureLab.CollatzDescentInteger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting completions of a fixed safe prefix

Starting at slope w, a suffix is admissible when w times
its running minimum is at least one. Prepending one step
reduces the problem to two new starting slopes.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def completions (w : ℝ) (n : ℕ) := sums n (fun m => mark 1 (w*m))

theorem completions_one (n : ℕ) : completions 1 n = count n := by
  simp [completions,count]

theorem completions_zero (w : ℝ) : completions w 0 = mark 1 w := by
  simp [completions,sums,total_zero]

theorem completions_bad (p : 0 ≤ w) (a : w < 1) (n : ℕ) : completions w n = 0 := by
  unfold completions sums total
  refine sum_eq_zero fun x _ => ?_
  have e := (mul_le_of_le_one_right p (low_le_one n x)).trans_lt a
  exact ite_eq_right e.not_ge

theorem clipped_mark (b : 1 ≤ w) (m : ℝ) :
    mark 1 (w * min 1 m) = mark 1 (w*m) := by
  have l := zero_le_one.trans b
  simp only [mark,mul_min_of_nonneg _ _ l,mul_one,le_min_iff,and_iff_right b]

theorem completions_next (b : 1 ≤ w) (n : ℕ) :
    completions w (n+1) = completions (w/2) n + completions (w*3/2) n := by
  rw [completions,sums_prepend,completions,completions]
  unfold sums total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [clipped_mark b,show w * (low n x / 2) = w/2*low n x by ring,
    show w*(3*low n x/2) = w*3/2*low n x by ring]

def live (k d : ℕ) : Prop := 2^k ≤ 3^d

instance liveDecidable (k d : ℕ) : Decidable (live k d) := inferInstanceAs (Decidable (2^k ≤ 3^d))

def heightSlope (k d : ℕ) := (3:ℝ)^d / 2^k

theorem heightSlope_pos (k d : ℕ) : 0 < heightSlope k d := by unfold heightSlope; positivity

theorem heightSlope_ok (k d : ℕ) : 1 ≤ heightSlope k d ↔ live k d := by
  rw [heightSlope,live,one_le_div (by positivity)]
  norm_cast

theorem heightSlope_children (k d : ℕ) :
    heightSlope k d / 2 = heightSlope (k+1) d ∧
    heightSlope k d * 3 / 2 = heightSlope (k+1) (d+1) := by
  unfold heightSlope
  rw [pow_succ,pow_succ]
  constructor <;> ring

end
end Descent
end ConjectureLab.Collatz
