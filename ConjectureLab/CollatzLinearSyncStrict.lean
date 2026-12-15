module

public import ConjectureLab.CollatzLinearSyncEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One digit suffices to control the whole sum at a strict maximum
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {S : Finset Row} {R : Row} {ξ : ℝ}

def nextValue (G J n k : ℕ) (R : Row) (S : Finset Row) (ξ : ℝ) (i : ℕ) :=
  value G J n (k+1) (branch 1 i R) (act S 1 i) (centre ξ 1 i)

theorem next_bound (G J n k : ℕ) (R : Row) (S : Finset Row) (ξ : ℝ) (i : ℕ) :
    nextValue G J n k R S ξ i ≤
      (∑ P ∈ S.erase R, term G (bar J n k S + 1) (branch 1 i R) (branch 1 i P)) +
        total (act S 1 i) (centre ξ 1 i) := by
  refine add_le_add ((energy_image G _ _ _ _ _ _ (erase_image S R 1 i)).trans ?_) le_rfl
  exact sum_le_sum fun _ _ => term_mono _ _ _ (bar_le _ _ _ (act_size _ _ _))

theorem mean_energy (h : Limits G J) (g : R.1 < G) (e : Unique S R) (w : ℝ) :
    mix bias R
      (∑ P ∈ S.erase R, term G (w+1) (branch 1 0 R) (branch 1 0 P))
      (∑ P ∈ S.erase R, term G (w+1) (branch 1 1 R) (branch 1 1 P)) ≤
      energy G w R S+S.card*(1000000000000000*(J:ℝ)^2) := by
  rw [mix_sum]
  have l (P) (p : P ∈ S.erase R) : (Duo.mk P R).see.gap < G := by
    have := e P p
    rw [gap_value]
    simp only
    omega
  refine (sum_le_sum (s := S.erase R)
    (fun P p => shifted (P := ⟨P,R⟩) h (e P p) (l P p) w)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset R S))) (by positivity))

theorem strict_step (h : Limits G J) (g : R.1 < G) (e : Unique S R)
    (f : Valid S ξ) (n k : ℕ) :
    ∃ i ≤ 1, nextValue G J n k R S ξ i ≤ value G J n k R S ξ + S.card*(bill J:ℝ) := by
  obtain ⟨i,l,b⟩ := pick_digit R (nextValue G J n k R S ξ)
  refine ⟨i,l,b.trans ((mix_mono bias R (next_bound _ _ _ _ _ _ _ 0)
    (next_bound _ _ _ _ _ _ _ 1)).trans ?_)⟩
  rw [mix_plus]
  have r := add_le_add (mean_energy h g e (bar J n k S)) (total_mix f R)
  exact r.trans (by
    rw [value]
    linarith only [mul_le_mul_of_nonneg_left (bill_bound h.pos)
      (Nat.cast_nonneg (α := ℝ) S.card),Nat.cast_nonneg (α := ℝ) S.card])

end
end ConjectureLab.Collatz.LinearSync
