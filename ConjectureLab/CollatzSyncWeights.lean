module

public import ConjectureLab.CollatzSyncEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite geometric estimate using the accumulated delay bound
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

theorem weight_next (j : ℕ) : weight (j+1) = weight j*(99/100) := pow_succ _ _

theorem weight_one : weight 0 = 1 := pow_zero _

theorem weight_anti : Antitone weight :=
  antitone_nat_of_succ_le fun i => by rw [weight_next]; linarith [weight_pos i]

theorem weighted_sum (t : ℕ) :
    (∑ i ∈ range t, ((i:ℝ)+1)*weight (i+1)) + (10000 + 100*t)*weight t ≤ 10000 := by
  induction t with
  | zero => norm_num [weight_one]
  | succ t ih =>
    rw [sum_range_succ,weight_next]
    push_cast
    linarith only [ih,weight_pos t,mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (weight_pos t).le]

theorem weighted_occupation (i t : ℕ) :
    weight (i+1)*spent t edge (here (i+1)) ≤
      ((i:ℝ)+1)*weight (i+1)*(16*(zeroTime t+1)) := by
  have c := Fusion.cost_le (i+1)
  rw [Fusion.cost] at c
  have g : (Fusion.delay (i+1):ℝ)+1 ≤ 4*((i:ℝ)+1) := by
    exact_mod_cast (show Fusion.delay (i+1)+1 ≤ 4*(i+1) by omega)
  have h := mul_le_mul_of_nonneg_right g (by linarith [zero_nonneg t] : 0 ≤ zeroTime t+1)
  have l := show spent t edge (here (i+1)) ≤ ((i:ℝ)+1)*(16*(zeroTime t+1)) by
    linarith only [h,occupation (Nat.succ_pos i) t]
  exact (mul_le_mul_of_nonneg_left l (weight_pos _).le).trans_eq (by ring)

theorem weighted_total (t : ℕ) :
    (∑ i ∈ range t, weight (i+1)*spent t edge (here (i+1))) + t*weight t ≤
      160000*(zeroTime t+1) := by
  have l := sum_le_sum (s := range t) fun i _ => weighted_occupation i t
  rw [← sum_mul] at l
  have h := mul_le_mul_of_nonneg_right (weighted_sum t)
    (by linarith [zero_nonneg t] : 0 ≤ 16*(zeroTime t+1))
  have p := weight_pos t
  have a := zero_nonneg t
  have b := Nat.cast_nonneg (α := ℝ) t
  linarith only [l,h,p,mul_nonneg a p.le,mul_nonneg b p.le,mul_nonneg (mul_nonneg a b) p.le]

end
end ConjectureLab.Collatz.Synchronization
