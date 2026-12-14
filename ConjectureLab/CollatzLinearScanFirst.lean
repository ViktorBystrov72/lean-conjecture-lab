module

public import ConjectureLab.CollatzLinearScanLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Initial loss is controlled by the logarithmic gap

For an odd input x the exact first payment is 1/(3x+1).
Summing the pointwise logarithmic inequality telescopes
over all shortcut steps of a lap.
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

def payment (x : ℕ) := if x%2=0 then 0 else weight 1 x / 3

theorem payment_le (px : 0 < x) :
    payment x ≤ gap 1 (oddSteps 1 x) + log (shortcut x) - log x := by
  have pos : (0:ℝ) < x := by exact_mod_cast px
  have up : (0:ℝ) < shortcut x := by exact_mod_cast (shortcut_positive px 1 : 0 < shortcut x)
  by_cases e : x%2=0
  · have a : (2:ℝ)*shortcut x = x :=
      by exact_mod_cast (by rw [shortcut,ite_eq_left e]; omega : 2*shortcut x=x)
    have b := congrArg log a
    rw [log_mul (by norm_num) up.ne'] at b
    simp only [gap,oddSteps,e,ite_true,Nat.zero_add,Nat.cast_zero,Nat.cast_one,payment]
    linarith only [b]
  have a : (2:ℝ)*shortcut x = 3*x+1 :=
    by exact_mod_cast (by rw [shortcut,ite_eq_right e]; omega : 2*shortcut x=3*x+1)
  have z := log_le_sub_one_of_pos
    (show (0:ℝ) < (3*x:ℝ)/(2*shortcut x) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) pos.ne',
    log_mul (by norm_num) up.ne',a] at z
  have b : (3*x:ℝ)/(3*x+1)-1 = -(weight 1 x / 3) := by
    rw [weight_eq,show orbit grow 1 x = 3*x+1 by exact grow_odd (by omega)]
    push_cast
    field_simp
    ring
  rw [b] at z
  simp only [gap,oddSteps,ite_eq_right e,Nat.zero_add,Nat.cast_one,payment]
  linarith only [z]

theorem path_payment (px : 0 < x) (t : ℕ) :
    ∑ i ∈ range t, payment (orbit shortcut i x) ≤
      gap t (oddSteps t x) + log (orbit shortcut t x) - log x := by
  induction t generalizing x with
  | zero => simp [gap,orbit,oddSteps]
  | succ t ih =>
    rw [sum_range_succ',show oddSteps (t+1) x = oddSteps t (shortcut x) + oddSteps 1 x by
      rw [Nat.add_comm,oddSteps_add,Nat.add_comm]; rfl]
    have a := ih (shortcut_positive px 1)
    change ∑ i ∈ range t, payment (orbit shortcut i (shortcut x)) ≤
      gap t (oddSteps t (shortcut x)) + log (orbit shortcut t (shortcut x)) -
      log (shortcut x) at a
    have b := payment_le px
    simp only [gap,Nat.cast_add,Nat.cast_one,orbit] at a b ⊢
    linarith only [a,b]

theorem first_load (h : Lap n P) : load n P 1 / 3 ≤ gap P (oddSteps P n) := by
  have a := path_payment h.pos P
  rw [h.loop,add_sub_cancel_right] at a
  rw [load,sum_div,odds,sum_filter,vertices,sum_image h.simple]
  simpa only [payment,ne_eq,ite_not] using a

end
end LinearScan
end ConjectureLab.Collatz
