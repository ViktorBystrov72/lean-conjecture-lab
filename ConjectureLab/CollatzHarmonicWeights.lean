module

public import ConjectureLab.CollatzHarmonicTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reading a reciprocal weight at its start

The inverse slope divided by the odd target is the reciprocal
of the normalized restored image. For every fixed positive start
this weight strictly decreases with depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def weight (d x : ℕ) : ℝ := (level d x)⁻¹

theorem weight_eq (d x : ℕ) : weight d x = (3:ℝ)^d / orbit grow d x := by
  rw [weight,level,inv_div]

theorem weight_nonneg (d x : ℕ) : 0 ≤ weight d x := by
  rw [weight_eq]
  positivity

theorem weight_pos (px : 0 < x) (d : ℕ) : 0 < weight d x := by
  rw [weight_eq]
  have := positive px d
  positivity

theorem weight_zero (x : ℕ) : weight 0 x = 1/(x:ℝ) := by
  simp only [weight_eq,pow_zero,orbit]

theorem weight_strict (px : 0 < x) : StrictAnti (fun d => weight d x) := by
  apply strictAnti_nat_of_succ_lt
  intro d
  have p := positive px d
  have q := positive px (d+1)
  have l : 3 * orbit grow d x < orbit grow (d+1) x := by
    rw [grow_add d 1]
    change _ < grow _
    rw [grow,ite_eq_right p.ne']
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have lr : (3:ℝ)*orbit grow d x < orbit grow (d+1) x := by exact_mod_cast l
  rw [weight_eq,weight_eq,div_lt_div_iff₀ (by positivity) (by positivity),pow_succ,mul_assoc]
  exact mul_lt_mul_of_pos_left lr (by positivity)

theorem weight_le (px : 0 < x) (d : ℕ) : weight d x ≤ 1/(x:ℝ) :=
  ((weight_strict px).antitone (Nat.zero_le d)).trans_eq (weight_zero x)

theorem survival_lt (px : 0 < x) (d : ℕ) : survival x < weight d x := by
  have p := positive px d
  have r : (0:ℝ) < orbit grow d x := by exact_mod_cast p
  rw [← iter_weight px d,weight_eq,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left ((survival_bounds _).2.trans_lt
    (one_div_lt_one_div_of_lt r (by linarith))) (by positivity)

theorem path_weight (a : Path t d x y) : weight d x = gain t d / y := by
  rw [weight_eq,Frontier.image_of_path a,gain,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_div]

theorem Chosen.weight_eq (a : Chosen d x y) : weight d x = best y d / y :=
  path_weight a.path

end
end OddMass
end ConjectureLab.Collatz
