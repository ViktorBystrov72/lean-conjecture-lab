module

public import ConjectureLab.CollatzLinearRouteShares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the two forward estimates with mass conservation
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {A : Rates} {ρ β γ S f g : ℝ}

theorem Shares.bound (s : Shares A ρ β γ) (d k : ℕ) (ps : 0 ≤ S)
    (pg : 0 ≤ g) (c : f ≤ g^(1-ρ)) :
    S*A.r^k*f ≤ ρ*(S*price^d) + β*(gain^d*(S*discount^k*g)) + γ*(S*g) := by
  have := price_pos
  have := gain_pos
  have := constants.1
  have := A.pos
  have e := geom_mean_le_arith_mean3_weighted s.left s.middle s.right
    (show 0 ≤ price^d by positivity) (show 0 ≤ gain^d*discount^k*g by positivity) pg s.sum
  calc
    _ ≤ S*((price^d)^ρ * (gain^d*discount^k)^β) * g^(1-ρ) :=
      (mul_le_mul_of_nonneg_left c (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.cancel d k) ps) (by positivity))
    _ = S*((price^d)^ρ * (gain^d*discount^k*g)^β * g^γ) := by
      rw [show 1-ρ=β+γ by linarith only [s.sum],rpow_add_of_nonneg pg s.middle s.right,
        mul_rpow (by positivity) pg]
      ring
    _ ≤ S*(ρ*price^d + β*(gain^d*discount^k*g) + γ*g) := mul_le_mul_of_nonneg_left e ps
    _ = _ := by ring

def short (m x : ℕ) := 𝔼 w ∈ flips m, fourier.path (2*m) x w * price^used m x w

def long (m : ℕ) (G : ℕ → ℝ) (x : ℕ) := 𝔼 w ∈ flips m, pay (m/2) (2*m) G w x

theorem short_mass (p : 128 ≤ m) (l : b ≤ m) : Mass b (2*m) (short m) := by
  constructor
  · exact fun _ _ => expect_nonneg fun _ _ =>
      mul_nonneg (fourier.bounds _ _ _).1 (pow_nonneg price_pos.le _)
  unfold short
  rw [← expect_sum_comm]
  exact expect_le (has_flips _) (fun _ hw => code_sum p l (mem_flips.mp hw))

theorem long_mass {G : ℕ → ℝ} (p : 128 ≤ m) (l : b ≤ m) (a : Mass b m G) :
    Mass b (2*m) (long m G) := by
  constructor
  · intro x hx
    exact expect_nonneg fun w hw => pay_nonneg l a.1 hx (by rw [mem_flips.mp hw]; omega) _
  unfold long
  rw [← expect_sum_comm]
  exact (forward (full_slice p l) (by omega) a.1).trans a.2

end
end ConjectureLab.Collatz.LinearRoute
