module

public import ConjectureLab.CollatzDescentSurvivors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Independent cutoffs for the size and the time of the test

Use actual trajectories in the first k blocks, count path
classes up to block N, and use a geometric envelope beyond N.
Each of the three parameters can be raised separately.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def band (k t j : ℕ) := if j < k then tested t j else untested j

def envelope (N : ℕ) : ℝ := 2 * (31/64)^N

def score (k N t : ℕ) := ∑ j ∈ range N, band k t j + envelope N

theorem band_nonneg (k t j : ℕ) : 0 ≤ band k t j := by
  rw [band]
  split
  · exact tested_nonneg _ _
  exact le_trans (by positivity) (untested_lower _)

theorem band_time (k j : ℕ) : Antitone (fun t => band k t j) := by
  intro s t b
  change band k t j ≤ band k s j
  rw [band,band]
  split
  · exact tested_anti j b
  exact le_rfl

theorem band_size (h : i ≤ k) (b : k ≤ t) (j : ℕ) :
    band k t j ≤ band i t j := by
  rw [band,band]
  split <;> split
  · exact le_rfl
  · exact tested_le (by omega)
  · omega
  exact le_rfl

theorem envelope_pos (N : ℕ) : 0 < envelope N := by unfold envelope; positivity

theorem envelope_step (j : ℕ) : untested j + envelope (j+1) < envelope j := by
  rw [envelope,envelope,pow_succ]
  linarith only [untested_upper j,show 0 < (31/64:ℝ)^j by positivity]

theorem envelope_limit : Tendsto envelope atTop (nhds 0) := by
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 31/64) (by norm_num)).const_mul 2
  rw [mul_zero] at a
  exact a

theorem score_pos (k N t : ℕ) : 0 < score k N t :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => band_nonneg _ _ _) (envelope_pos _)

theorem score_time (k N : ℕ) : Antitone (score k N) :=
  fun _ _ h => add_le_add (sum_le_sum fun j _ => band_time k j h) le_rfl

theorem score_size (h : i ≤ k) (b : k ≤ t) (N : ℕ) :
    score k N t ≤ score i N t :=
  add_le_add (sum_le_sum fun j _ => band_size h b j) le_rfl

theorem score_step (h : k ≤ n) (t : ℕ) : score k (n+1) t < score k n t := by
  rw [score,score,sum_range_succ,add_assoc,show band k t n = untested n from ite_eq_right h.not_gt]
  exact add_lt_add_right (envelope_step n) _

theorem score_bound (h : k ≤ i) (l : i ≤ n) (t : ℕ) :
    score k n t ≤ score k i t := by
  induction l with
  | refl => exact le_rfl
  | step l ih => exact (score_step (h.trans l) _).le.trans ih

def diagonal (n : ℕ) := score n n n

theorem diagonal_strict : StrictAnti diagonal := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (score_size (Nat.le_succ n) le_rfl _).trans_lt
    ((score_step le_rfl _).trans_le (score_time _ _ (Nat.le_succ n)))

end
end Descent
end ConjectureLab.Collatz
