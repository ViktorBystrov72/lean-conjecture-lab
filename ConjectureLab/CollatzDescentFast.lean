module

public import ConjectureLab.CollatzDescentStopped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First exits within the binary length of the start

A fast exit above B forces a slope threshold common to the
whole block. Its contribution to the finite deficit is at most
8/(3(B+1)) per block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def hurdle (B k : ℕ) : ℝ := ((B:ℝ)+1)/(8/3 * 2^k)

theorem hurdle_pos (B k : ℕ) : 0 < hurdle B k := by unfold hurdle; positivity

theorem fast_hit (b : 2^k ≤ x) (l : x < 2^(k+1)) (h : t ≤ k)
    (e : B < orbit shortcut t x) : Hit (hurdle B k) k x := by
  have a : correction t x ≤ x := by
    have j : (2:ℝ)^t ≤ x := by exact_mod_cast (Nat.pow_le_pow_right (by decide) h).trans b
    linarith only [correction_cap t x,j]
  have u : (x:ℝ) < 2^(k+1) := by exact_mod_cast l
  rw [pow_succ] at u
  have z : (B:ℝ)+1 ≤ orbit shortcut t x := by exact_mod_cast e
  refine ⟨t,h,?_⟩
  rw [hurdle,div_le_iff₀ (by positivity)]
  linarith only [z,endpoint t x,mul_le_mul_of_nonneg_left a (slope_pos t x).le,
    mul_lt_mul_of_pos_left u (slope_pos t x)]

def fast (B x : ℕ) : ℝ := if x = 0 then 0 else
  let k := Nat.log 2 x
  8/3/((B:ℝ)+1) / 2^k * stopped (hurdle B k) k x

theorem fast_nonneg (B x : ℕ) : 0 ≤ fast B x := by
  rw [fast]
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (stopped_nonneg (hurdle_pos _ _).le _ _)

theorem supply_fast (p : 0 < x) (l : t ≤ Nat.log 2 x) (e : B < orbit shortcut t x) :
    Flux.supply x ≤ fast B x := by
  have b := Nat.pow_log_le_self 2 p.ne'
  have h := fast_hit b (Nat.lt_pow_succ_log_self (by decide) _) l e
  have a : (2:ℝ)^Nat.log 2 x ≤ x := by exact_mod_cast b
  have u : ((2:ℝ)^Nat.log 2 x)^2 ≤ x*(x+1:ℝ) :=
    (pow_le_pow_left₀ (by positivity) a 2).trans (by nlinarith only [Nat.cast_nonneg (α := ℝ) x])
  rw [Flux.supply,fast,ite_eq_right p.ne']
  dsimp only
  rw [stopped,ite_eq_left h,hurdle]
  refine (one_div_le_one_div_of_le (by positivity) u).trans_eq ?_
  field_simp

theorem fast_block (B k : ℕ) : block (fast B) k ≤ 8/3/((B:ℝ)+1) := by
  have e (i : ℕ) (b : i ∈ range (2^k)) :
      fast B (2^k+i) = 8/3/((B:ℝ)+1)/2^k * stopped (hurdle B k) k i := by
    simp only [fast,ite_eq_right (show 2^k+i ≠ 0 by positivity),side_log (mem_range.mp b)]
    rw [show stopped (hurdle B k) k (2^k+i) = stopped (hurdle B k) k i by
      simpa using stopped_lift k i 1 (hurdle B k)]
  rw [block,sum_congr rfl e,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (stopped_total _ _) (by positivity)).trans_eq ?_
  rw [div_mul_cancel₀ _ (by positivity)]

end
end Descent
end ConjectureLab.Collatz
