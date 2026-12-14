module

public import ConjectureLab.CollatzLinearScanFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing a single payment with a full revolution

The stock falls by at most d times the gap during the
first d odd inputs. Advancing one full lap multiplies it
by the exponential of the negative gap.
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

theorem lap_factor (h : Lap n P) (hx : x ∈ vertices n P) (d : ℕ) :
    weight (d+oddSteps P n) x = exp (-gap P (oddSteps P n)) * weight d x := by
  have e := Frontier.image_of_path (loop_at h hx)
  have g := gain_gap P (oddSteps P n) 1
  simp only [Nat.mul_one,Nat.cast_one,neg_one_mul,InverseMass.gain] at g
  rw [weight_eq,weight_eq,Nat.add_comm d,grow_add,e,grow_scale,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,← g]
  ring

theorem stock_return (h : Lap n P) (d : ℕ) :
    stock n P (d+oddSteps P n) = exp (-gap P (oddSteps P n)) * stock n P d := by
  rw [stock,stock,mul_sum]
  exact sum_congr rfl fun x hx => by
    rw [retained,retained,lap_factor h (mem_filter.mp hx).1,mul_left_comm]

theorem stock_lower (h : Lap n P) (d : ℕ) :
    (oddSteps P n:ℝ) - d*gap P (oddSteps P n) ≤ stock n P d := by
  have e : stock n P 0 - stock n P (0+d) ≤ (d:ℝ)*gap P (oddSteps P n) := by
    rw [load_sum h]
    refine (sum_le_sum (g := fun _ => gap P (oddSteps P n)) fun i _ =>
      (div_le_div_of_nonneg_right (load_anti h (by omega : 1 ≤ 0+i+1))
        (by norm_num : (0:ℝ) ≤ 3)).trans (first_load h)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_range]
  rw [stock_zero h,zero_add] at e
  exact sub_le_comm.mp e

theorem lap_loss (h : Lap n P) (d : ℕ) :
    (1-exp (-gap P (oddSteps P n))) * stock n P d ≤
      oddSteps P n * (load n P d / 3) := by
  rw [sub_mul,one_mul,← stock_return h,load_sum h]
  refine (sum_le_sum (g := fun _ => load n P d / 3) fun i _ =>
    div_le_div_of_nonneg_right (load_anti h (by omega : d ≤ d+i+1)) (by norm_num)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]

end
end LinearScan
end ConjectureLab.Collatz
