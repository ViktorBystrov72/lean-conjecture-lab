module

public import ConjectureLab.CollatzTiltWaiting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the weighted time spent away from absorption
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

theorem rent_le (P : Duo) : rent P ≤ gauge P := by
  have h := mul_le_mul_of_nonneg_left (live_le P.see) (weight_pos P.see.gap).le
  rw [mul_one] at h
  exact h.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num : (99/100:ℝ) ≤ 199/200) P.see.gap)

variable (θ : Bias) (P : Duo)

theorem held_child : advance θ held P ≤ 400*gauge P := by
  have h (i : ℕ) : held (P.next i) ≤ 400*gauge P :=
    (held_bound _).trans (by linarith only [gauge_child P i])
  exact (mix_mono θ _ (h 0) (h 1)).trans_eq (mix_same θ _ _)

theorem waiting_cost (h : ¬P.see.mixed) (g : 0 < P.see.gap) :
    4*advance θ held P + rent P ≤ 4*held P := by
  have a (i : ℕ) (e : (P.see.child i).gap=P.see.gap) :
      held (P.next i) = weight P.see.gap * funds (P.next i).see := by
    rw [held,next_gap,e]
  have e := mul_le_mul_of_nonneg_left (funds_drop θ P h g) (weight_pos P.see.gap).le
  rw [advance,a 0 (same_gap h).1,a 1 (same_gap h).2,mix_scale,held,rent,cost]
  linarith only [e,mul_le_mul_of_nonneg_left (live_le P.see) (weight_pos P.see.gap).le]

theorem charge :
    4*advance θ held P + rent P ≤ 4*held P + 1601*motion P + returns P := by
  by_cases h : P.see.mixed
  · rw [motion,ite_eq_left h]
    linarith only [held_child θ P,rent_le P,held_nonneg P,returns_nonneg P]
  rw [motion,ite_eq_right h]
  rcases Nat.eq_zero_or_pos P.see.gap with e|e
  · have z (i : ℕ) (b : (P.see.child i).gap=P.see.gap) : held (P.next i)=0 := by
      rw [held,funds,next_gap,b,ite_eq_left e,mul_zero]
    rw [advance,z 0 (same_gap h).1,z 1 (same_gap h).2,mix_same,rent,cost,home_live e,e,
      weight_one,returns]
    linarith [held_nonneg P]
  linarith only [waiting_cost θ P h e,returns_nonneg P]

theorem rent_sum (t : ℕ) :
    visitSum θ t P rent ≤ 400000000*(visitSum θ t P returns+1) := by
  have e := (visitSum θ t P).mono (fun Q => charge θ Q)
  simp only [Mass.scale,Mass.plus] at e
  linarith only [e,telescope θ P held t,held_le P,(mean θ t P).nonneg held_nonneg,
    motion_sum θ P t,(visitSum θ t P).nonneg returns_nonneg]

end
end ConjectureLab.Collatz.Tilt
