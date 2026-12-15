module

public import ConjectureLab.CollatzTiltDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration of the drift inequality within a prescribed binary length
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

theorem gap_follow (P : Duo) (t z : ℕ) : (P.follow t z).see.gap ≤ P.see.gap+t := by
  have a := oddSteps_le t (3^P.ref.1*z+P.ref.2)
  have b := oddSteps_le t (3^P.row.1*z+P.row.2)
  simp only [gap_value,Duo.follow,branch,label]
  omega

variable {θ : Bias} (σ : Scale θ)

theorem drift (P : Duo) (h : P.see.gap+1 < 2^n) (l : n+2 ≤ σ.L) :
    advance θ (potential σ) P ≤ (1-σ.rate/8)*potential σ P + σ.rate*returns P := by
  have u (i : ℕ) := bounded_funds σ ((gap_next P i).trans_lt h) l
  have q := mul_nonneg σ.pos.le (returns_nonneg P)
  by_cases f : P.see.mixed
  · exact (active_drift σ f (u 0) (u 1)).trans (le_add_of_nonneg_right q)
  rcases Nat.eq_zero_or_pos P.see.gap with e|e
  · exact equal_drift σ f e
  exact (wait_drift σ f e (bounded_funds σ (by omega : P.see.gap < 2^n) l)).trans
    (le_add_of_nonneg_right q)

theorem drift_mean (P : Duo) (h : P.see.gap+(t+1) < 2^n) (l : n+2 ≤ σ.L) :
    mean θ (t+1) P (potential σ) ≤
      (1-σ.rate/8)*mean θ t P (potential σ) + σ.rate*mean θ t P returns := by
  rw [← mean_advance,← Mass.scale,← Mass.scale,← Mass.plus]
  apply (digits θ t P.ref).mono
  intro z
  exact drift σ (P.follow t z) (by have := gap_follow P t z; omega : _ < 2^n) l

theorem exp_decay (P : Duo) (h : P.see.gap+t < 2^n) (l : n+2 ≤ σ.L) :
    mean θ t P (potential σ) ≤
      (1-σ.rate/8)^t*potential σ P + σ.rate*visitSum θ t P returns := by
  induction t with
  | zero => simp [mean_zero,visits_eq]
  | succ t ih =>
    have d := drift_mean σ P h l
    have e := mul_le_mul_of_nonneg_left (ih (by omega)) (rate_factor σ)
    have g : visitSum θ (t+1) P returns = visitSum θ t P returns + mean θ t P returns :=
      sum_range_succ _ _
    rw [g,pow_succ]
    linarith only [d,e,mul_nonneg (sq_nonneg σ.rate) ((visitSum θ t P).nonneg returns_nonneg)]

set_option exponentiation.threshold 512 in
theorem biased_pair (P : Duo) (a : P.row.1 ≤ P.ref.1) (b : flux P ≤ 1)
    (h : P.see.gap+t < 2^n) (l : n+2 ≤ σ.L) :
    mean θ t P Duo.alive ≤
      (1-σ.rate/8)^t*(2*ratio θ P) + (σ.rate+3*θ.η)*2^460 := by
  have v := (mean θ t P).mono (live_cover σ)
  rw [Mass.plus] at v
  have d := exp_decay σ P h l
  have u := potential_le σ (P := P) (bounded_funds σ (by omega : P.see.gap < 2^n) l)
  have w := pow_nonneg (rate_factor σ) t
  linarith only [v,d,mul_le_mul_of_nonneg_left u w,excess_bound θ P a b t,
    mul_le_mul_of_nonneg_left (uniform_returns θ P b t) σ.pos.le]

end
end ConjectureLab.Collatz.Tilt
