module

public import ConjectureLab.CollatzTiltPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected decrease at an active step or a wait with unequal counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable {θ : Bias} (σ : Scale θ) {P : Duo}

theorem mixed_alive (h : P.see.mixed) : P.alive=1 :=
  (alive_eq P).trans (yes (fun e => (mixed_iff P 0 (by decide)).mp h
    (congrArg (fun R => parity R 0) e)))

theorem positive_alive (g : 0 < P.see.gap) : P.alive=1 := by
  rw [Duo.alive,live_eq,yes (Or.inl g.ne')]

theorem active_drift (h : P.see.mixed) (u : funds (P.next 0).see ≤ σ.L)
    (v : funds (P.next 1).see ≤ σ.L) :
    advance θ (potential σ) P ≤ (1-σ.rate/8)*potential σ P := by
  have e := mix_mono θ P.ref (potential_up σ u) (potential_up σ v)
  rw [mix_scale] at e
  have q := ratio_mean θ h
  unfold advance at q ⊢
  rw [q,← mul_assoc] at e
  refine e.trans ((mul_le_mul_of_nonneg_right ?_ (ratio_pos θ P).le).trans
    (mul_le_mul_of_nonneg_left (potential_down σ (mixed_alive h)) (rate_factor σ)))
  linarith only [rate_le σ,sq_nonneg θ.η,sq_nonneg (θ.η^2)]

theorem wait_drift (h : ¬P.see.mixed) (g : 0 < P.see.gap) (u : funds P.see ≤ σ.L) :
    advance θ (potential σ) P ≤ (1-σ.rate/8)*potential σ P := by
  have l := funds_drop θ P h g
  have e := mix_mono θ P.ref (alive_le (P.next 0)) (alive_le (P.next 1))
  rw [mix_same] at e
  have a : advance θ (potential σ) P ≤ potential σ P - ratio θ P * (σ.rate/4) := by
    unfold advance potential
    rw [ratio_hold θ h 0 (by decide),ratio_hold θ h 1 le_rfl,mix_scale,mix_plus,
      mix_scale,positive_alive g,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (ratio_pos θ _).le
    linarith only [e,mul_le_mul_of_nonneg_left l σ.pos.le]
  linarith only [a,mul_le_mul_of_nonneg_left (potential_le σ u) σ.pos.le]

theorem equal_drift (h : ¬P.see.mixed) (g : P.see.gap = 0) :
    advance θ (potential σ) P ≤ (1-σ.rate/8)*potential σ P + σ.rate*returns P := by
  have f (i : ℕ) (l : i ≤ 1) (e : (P.see.child i).gap = P.see.gap) :
      potential σ (P.next i) ≤ P.alive := by
    rw [potential,ratio_hold θ h i l,ratio_one θ g,funds,next_gap,e,ite_eq_left g,
      mul_zero,add_zero,one_mul]
    exact alive_next P i
  have a := mix_mono θ P.ref (f 0 (by decide) (same_gap h).1) (f 1 le_rfl (same_gap h).2)
  rw [mix_same] at a
  have b : potential σ P = P.alive := by
    rw [potential,ratio_one θ g,funds,ite_eq_left g,mul_zero,add_zero,one_mul]
  rw [b,show returns P=P.alive from (home_live g).symm]
  exact a.trans (by linarith only [mul_nonneg σ.pos.le (alive_nonneg P)])

end
end ConjectureLab.Collatz.Tilt
