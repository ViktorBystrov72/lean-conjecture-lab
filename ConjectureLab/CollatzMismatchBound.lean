module

public import ConjectureLab.CollatzMismatchNext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous polynomial bound on the observation budget
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem narrow_first (f : RecordSteps.First m q v)
    (l : 2*(3*(m:ℝ)+1)*gap q v < 1) : q < 4*(3*m+1) := by
  obtain ⟨j,w,h⟩ := f.neighbor
  have g : 1 ≤ 2*(3*(m:ℝ)+1)*|gap (q-j) (v-w)| := by
    rw [h.opposite]
    linarith only [f.previous_miss h,l]
  exact_mod_cast (by linarith only [h.bound g] : (q:ℝ) < 4*(3*m+1))

theorem width (a : Neighbor p u q v) (l : 1 ≤ 2*(3*(m:ℝ)+1)*gap q v) :
    p-q < 4*(3*m+1) := by
  have z : ((p-q:ℕ):ℝ)*gap q v < 2 := by
    rw [Nat.cast_sub a.short.le]
    linarith only [a.log_det,log_upper,mul_lt_mul_of_pos_left a.larger
      (by exact_mod_cast a.pos : (0:ℝ) < q)]
  have f := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (p-q))
  have g := mul_lt_mul_of_pos_left z (by positivity : (0:ℝ)<2*(3*m+1))
  exact_mod_cast (by linarith only [f,g] : ((p-q:ℕ):ℝ) < 4*(3*m+1))

def span (n : ℕ) := 4*(3*(2*n+1)+1)

theorem Schedule.small (h : Schedule n p u q v) :
    ∃ j w, 0 < j ∧ j < span n ∧ (p:ℝ)*|gap j w| < 4 := by
  let m := 2*n+1
  have a := h.pair
  rcases lt_or_ge (2*(3*(m:ℝ)+1)*gap q v) 1 with l|l
  · have b := narrow_first h.first l
    refine ⟨q,v,a.pos,b,?_⟩
    have r : (q:ℝ) < 4*(3*m+1) := by exact_mod_cast b
    have f := mul_lt_mul_of_pos_right r a.good
    have g := mul_lt_mul_of_pos_left a.larger (by exact_mod_cast a.pos : (0:ℝ) < q)
    rw [abs_of_pos a.good]
    linarith only [a.log_det,g,log_upper,l,f]
  exact ⟨_,_,Nat.sub_pos_of_lt a.short,width a l,a.product.trans (by norm_num)⟩

theorem Schedule.bound (h : Schedule n p u q v) : p < 64*(span n)^15 := by
  obtain ⟨j,w,l,b,e⟩ := h.small
  have f : 1 ≤ 16*(j:ℝ)^15 * |gap j w| := LogTwoThree.uniform_bound l w
  have g : (p:ℝ) < 64*j^15 := by
    apply lt_of_mul_lt_mul_right _ (abs_nonneg (gap j w))
    linarith only [e,f]
  exact lt_of_lt_of_le (by exact_mod_cast g : p < 64*j^15)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _))

theorem Schedule.finite (h : Schedule n p u q v) (a : span n ≤ 2^2049) :
    p^2 < 4096*(span n)^3 := by
  obtain ⟨j,w,l,b,e⟩ := h.small
  have f : 1 ≤ 256*(j:ℝ)^3 * |gap j w|^2 := LogTwoThree.finite_bound l (b.trans_le a) w
  have z := pow_lt_pow_left₀ e (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow] at z
  have g : (p:ℝ)^2 < 4096*j^3 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg |gap j w|)
    linarith only [z,f]
  exact lt_of_lt_of_le (by exact_mod_cast g : p^2 < 4096*j^3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _))

end
end ConjectureLab.Collatz.Mismatch
