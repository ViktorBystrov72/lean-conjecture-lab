module

public import ConjectureLab.CollatzSyncCylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the next digit with a small bias toward an even reference input
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

abbrev Row := ℕ × ℕ

def parity (P : Row) (i : ℕ) := tick (3^P.1*i+P.2)

theorem parity_sum (P : Row) : parity P 0 + parity P 1 = 1 := by
  rw [parity,parity,tick_zero,add_comm,tick_one]

theorem parity_le (P : Row) (i : ℕ) : parity P i ≤ 1 := by
  unfold parity tick
  omega

theorem branch_step (P : Row) (i : ℕ) :
    branch 1 i P = (P.1+parity P i, shortcut (3^P.1*i+P.2)) :=
  one_label _ _

structure Bias where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/1000000

variable (θ : Bias) (P : Row)

def vote (i : ℕ) : ℝ := if parity P i = 0 then (1+θ.η)/2 else (1-θ.η)/2

def mix (x y : ℝ) := vote θ P 0 * x + vote θ P 1 * y

theorem vote_bounds (i : ℕ) : 1/4 ≤ vote θ P i ∧ vote θ P i ≤ (1+θ.η)/2 := by
  unfold vote
  split <;> constructor <;> linarith [θ.small,θ.pos]

theorem vote_pos (i : ℕ) : 0 < vote θ P i :=
  lt_of_lt_of_le (by norm_num) (vote_bounds θ P i).1

theorem vote_sum : vote θ P 0 + vote θ P 1 = 1 := by
  unfold vote
  have := parity_sum P
  split_ifs <;> first | omega | ring

theorem mix_same (x : ℝ) : mix θ P x x = x := by
  rw [mix,← add_mul,vote_sum,one_mul]

theorem mix_mono {x y u v : ℝ} (a : x ≤ u) (b : y ≤ v) :
    mix θ P x y ≤ mix θ P u v :=
  add_le_add (mul_le_mul_of_nonneg_left a (vote_pos θ _ _).le)
    (mul_le_mul_of_nonneg_left b (vote_pos θ _ _).le)

theorem mix_le {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    mix θ P x y ≤ (1+θ.η)*((x+y)/2) := by
  refine (add_le_add (mul_le_mul_of_nonneg_right (vote_bounds θ P 0).2 a)
    (mul_le_mul_of_nonneg_right (vote_bounds θ P 1).2 b)).trans_eq ?_
  ring

theorem mix_plus (x y u v : ℝ) :
    mix θ P (x+u) (y+v) = mix θ P x y + mix θ P u v := by unfold mix; ring

theorem mix_scale (c x y : ℝ) : mix θ P (c*x) (c*y) = c*mix θ P x y := by
  unfold mix
  ring

end
end ConjectureLab.Collatz.Tilt
