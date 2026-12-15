module

public import ConjectureLab.CollatzTiltCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A contracting quantity for pairs that have yet to meet
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

/-- L bounds the truncated valuation over the whole remaining horizon. -/
structure Scale (θ : Bias) where
  L : ℕ
  large : 1 ≤ L
  rate : ℝ
  pos : 0 < rate
  budget : rate * L ≤ θ.η^2/8

variable {θ : Bias} (σ : Scale θ)

def potential (P : Duo) := ratio θ P * (P.alive + σ.rate*funds P.see)

theorem bias_square (θ : Bias) : θ.η^2 ≤ θ.η := by nlinarith [θ.pos,θ.small]

theorem rate_le : σ.rate ≤ θ.η^2/8 :=
  (le_mul_of_one_le_right σ.pos.le (by exact_mod_cast σ.large : (1:ℝ) ≤ σ.L)).trans σ.budget

theorem rate_small : σ.rate ≤ 1 := by linarith only [rate_le σ,bias_square θ,θ.small]

theorem rate_factor : 0 ≤ 1-σ.rate/8 := by linarith only [rate_small σ]

theorem potential_nonneg (P : Duo) : 0 ≤ potential σ P :=
  mul_nonneg (ratio_pos _ _).le (add_nonneg (alive_nonneg _)
    (mul_nonneg σ.pos.le (funds_nonneg _)))

theorem bounded_funds {Q : Node} (l : Q.gap < 2^n) (r : n+2 ≤ σ.L) :
    funds Q ≤ σ.L := by
  have h : Nat.log 2 Q.gap ≤ n := by
    rcases Nat.eq_zero_or_pos Q.gap with e|e
    · simp [e]
    exact le_of_not_gt fun u => l.not_ge
      ((Nat.pow_le_pow_right (by decide) u.le).trans (Nat.pow_log_le_self 2 e.ne'))
  exact (fund_bound Q).trans (by exact_mod_cast (show Nat.log 2 Q.gap + 2 ≤ σ.L by omega))

theorem potential_up {P : Duo} (b : funds P.see ≤ σ.L) :
    potential σ P ≤ (1+θ.η^2/8)*ratio θ P := by
  rw [potential,mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add (alive_le P)
    ((mul_le_mul_of_nonneg_left b σ.pos.le).trans σ.budget)) (ratio_pos _ _).le

theorem potential_le {P : Duo} (b : funds P.see ≤ σ.L) :
    potential σ P ≤ 2*ratio θ P := by
  refine (potential_up σ b).trans (mul_le_mul_of_nonneg_right ?_ (ratio_pos _ _).le)
  linarith only [bias_square θ,θ.small]

theorem potential_down {P : Duo} (h : P.alive=1) : ratio θ P ≤ potential σ P := by
  rw [potential,h]
  exact le_mul_of_one_le_right (ratio_pos _ _).le
    (le_add_of_nonneg_right (mul_nonneg σ.pos.le (funds_nonneg _)))

theorem live_cover (P : Duo) : P.alive ≤ potential σ P + excess θ P := by
  by_cases h : P.row = P.ref
  · rw [alive_eq,no (not_not.mpr h)]
    exact add_nonneg (potential_nonneg _ _) (le_max_right _ _)
  have f : P.alive=1 := (alive_eq P).trans (yes h)
  rw [f]
  have g := potential_down σ f
  rcases le_total P.row.1 P.ref.1 with e|e
  · exact ((ratio_ge θ e).trans g).trans (le_add_of_nonneg_right (le_max_right _ _))
  have p := ratio_pos θ P
  have u := ratio_le θ e
  rw [excess,loss_cube p.le u]
  have b : ratio θ P ^ 3 ≤ ratio θ P :=
    pow_le_of_le_one p.le u (by decide)
  linarith only [g,b]

end
end ConjectureLab.Collatz.Tilt
