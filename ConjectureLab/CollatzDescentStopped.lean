module

public import ConjectureLab.CollatzDescentBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stopping the slope at an upper barrier

Once a path reaches a threshold, keep the threshold as its
value. At an earlier stage the two possible next multipliers
average to one. This gives a maximal inequality with constant
one, with no factor for the number of possible hitting times.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Classical

def Hit (c : ℝ) (k x : ℕ) := ∃ i ≤ k, c ≤ Peaks.slope i x

def stopped (c : ℝ) (k x : ℕ) := if Hit c k x then c else Peaks.slope k x

theorem stopped_nonneg (p : 0 ≤ c) (k x : ℕ) : 0 ≤ stopped c k x := by
  rw [stopped]
  split
  · exact p
  exact (slope_pos _ _).le

theorem stopped_lift (k x z : ℕ) (c : ℝ) :
    stopped c k (2^k*z+x) = stopped c k x := by
  have e : Hit c k (2^k*z+x) ↔ Hit c k x := by
    constructor <;> rintro ⟨i,b,h⟩
    · exact ⟨i,b,h.trans_eq (slope_lift b x z)⟩
    exact ⟨i,b,h.trans_eq (slope_lift b x z).symm⟩
  simp only [stopped,e,slope_lift le_rfl]

theorem stopped_at (h : Hit c k x) : stopped c (k+1) x = c := by
  obtain ⟨i,l,b⟩ := h
  exact ite_eq_left (show Hit c (k+1) x from ⟨i,by omega,b⟩)

theorem stopped_before (h : ¬ Hit c k x) : stopped c (k+1) x ≤ Peaks.slope (k+1) x := by
  rw [stopped]
  split
  · rename_i a
    obtain ⟨i,b,l⟩ := a
    rcases eq_or_lt_of_le b with rfl|e
    · exact l
    exact (h ⟨i,by omega,l⟩).elim
  exact le_rfl

theorem stopped_pair (c : ℝ) (k x : ℕ) :
    stopped c (k+1) x + stopped c (k+1) (2^k+x) ≤ 2*stopped c k x := by
  by_cases h : Hit c k x
  · obtain ⟨i,l,b⟩ := h
    have e : Hit c k (2^k+x) :=
      ⟨i,l,b.trans_eq (by simpa using (slope_lift l x 1).symm)⟩
    rw [stopped_at (show Hit c k x from ⟨i,l,b⟩),stopped_at e,stopped,
      ite_eq_left (show Hit c k x from ⟨i,l,b⟩),two_mul]
  have e : ¬ Hit c k (2^k+x) := by
    rintro ⟨i,b,l⟩
    exact h ⟨i,b,l.trans_eq (by simpa using slope_lift b x 1)⟩
  refine (add_le_add (stopped_before h) (stopped_before e)).trans_eq ?_
  rw [stopped,ite_eq_right h]
  linarith only [pair k x (fun w => w)]

theorem stopped_total (c : ℝ) (k : ℕ) :
    ∑ x ∈ range (2^k), stopped c k x ≤ (2:ℝ)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,sum_range_one,stopped]
    split
    · rename_i a
      obtain ⟨i,b,l⟩ := a
      simpa [show i = 0 by omega] using l
    simp
  | succ k ih =>
    rw [pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib,pow_succ' (2:ℝ)]
    refine (sum_le_sum fun x _ => stopped_pair c k x).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

end
end Descent
end ConjectureLab.Collatz
