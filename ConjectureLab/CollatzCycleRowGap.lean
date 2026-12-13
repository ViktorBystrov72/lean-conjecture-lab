module

public import ConjectureLab.CollatzHarmonicExample
public import ConjectureLab.CollatzClockStrips
public import ConjectureLab.CollatzPhase
public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Charging a cycle gap to its odd vertices

Summing logarithms over a simple circuit bounds three times
its log gap by the ordinary reciprocal sum over the odd vertices.
The odd count is at least half the shortcut period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

def charge (x : ℕ) : ℝ := if x%2=0 then 0 else 1/x

def odds (n p : ℕ) : Finset ℕ := (vertices n p).filter fun x => x%2≠0

theorem step_charge (px : 0 < x) :
    3*(gap 1 (oddSteps 1 x) + Real.log (shortcut x) - Real.log x) ≤ charge x := by
  have pos : (0:ℝ) < x := by exact_mod_cast px
  have up : (0:ℝ) < shortcut x := by exact_mod_cast (shortcut_positive px 1 : 0 < shortcut x)
  by_cases e : x%2=0
  · have a : (2:ℝ)*shortcut x = x :=
      by exact_mod_cast (by rw [shortcut,ite_eq_left e]; omega : 2*shortcut x=x)
    have b := congrArg Real.log a
    rw [Real.log_mul (by norm_num) up.ne'] at b
    simp only [gap,oddSteps,e,ite_true,Nat.zero_add,Nat.cast_zero,Nat.cast_one,charge]
    linarith only [b]
  have a : (2:ℝ)*shortcut x = 3*x+1 :=
    by exact_mod_cast (by rw [shortcut,ite_eq_right e]; omega : 2*shortcut x=3*x+1)
  have z := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 2*shortcut x/(3*x:ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) up.ne',
    Real.log_mul (by norm_num) pos.ne'] at z
  rw [a,show (3*x+1)/(3*x:ℝ)-1 = 1/x/3 by field_simp; ring] at z
  simp only [gap,oddSteps,ite_eq_right e,Nat.zero_add,Nat.cast_one,charge]
  linarith only [z]

theorem segment_charge (px : 0 < x) (t : ℕ) :
    3*(gap t (oddSteps t x) + Real.log (orbit shortcut t x) - Real.log x) ≤
      ∑ i ∈ range t, charge (orbit shortcut i x) := by
  induction t generalizing x with
  | zero => simp [gap,orbit,oddSteps]
  | succ t ih =>
    rw [sum_range_succ',show oddSteps (t+1) x = oddSteps t (shortcut x) + oddSteps 1 x by
      rw [Nat.add_comm,oddSteps_add,Nat.add_comm]; rfl]
    have a := ih (shortcut_positive px 1)
    change 3*(gap t (oddSteps t (shortcut x)) + Real.log (orbit shortcut t (shortcut x)) -
      Real.log (shortcut x)) ≤ ∑ i ∈ range t, charge (orbit shortcut i (shortcut x)) at a
    have b := step_charge px
    simp only [gap,Nat.cast_add,Nat.cast_one,orbit] at a b ⊢
    linarith only [a,b]

theorem odd_charge (h : Periods.Lap n p) :
    3*gap p (oddSteps p n) ≤ ∑ x ∈ odds n p, 1/(x:ℝ) := by
  have a := segment_charge h.pos p
  rw [h.loop,add_sub_cancel_right] at a
  rw [odds,sum_filter,vertices,sum_image h.simple]
  simpa only [charge,ne_eq,ite_not] using a

theorem slope_cap (t x : ℕ) :
    2^t * orbit shortcut t x ≤ 4^oddSteps t x*x := by
  induction t generalizing x with
  | zero => simp [orbit,oddSteps]
  | succ t ih =>
    rw [orbit,oddSteps,pow_succ,mul_right_comm,pow_add,mul_assoc (4^_)]
    apply (Nat.mul_le_mul_right 2 (ih (shortcut x))).trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [shortcut]
    split <;> norm_num <;> omega

theorem time_bound (h : Periods.Lap n p) : p ≤ 2*oddSteps p n := by
  have b := slope_cap p n
  rw [h.loop] at b
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact Nat.le_of_mul_le_mul_right b h.pos

theorem gap_cap (h : Periods.Lap n p) : gap p (oddSteps p n) ≤ 267 := by
  have a := periodic_track.cost 0 h.sub (fun _ hx => h.vertex_pos hx)
  simpa using h.bound.trans a

end
end CycleRows
end ConjectureLab.Collatz
