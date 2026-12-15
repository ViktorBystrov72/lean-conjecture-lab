module

public import ConjectureLab.CollatzLinearSyncBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sum of shifted squares omitting one maximum
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {S : Finset Row} {P R : Row} {ξ : ℝ}

def term (G : ℕ) (w : ℝ) (R P : Row) := square (score G ⟨P,R⟩ + w)

def energy (G : ℕ) (w : ℝ) (R : Row) (S : Finset Row) :=
  ∑ P ∈ S.erase R, term G w R P

def value (G J n k : ℕ) (R : Row) (S : Finset Row) (ξ : ℝ) :=
  energy G (bar J n k S) R S + total S ξ

theorem energy_pos (G : ℕ) (w : ℝ) (R : Row) (S : Finset Row) :
    0 ≤ energy G w R S := sum_nonneg fun _ _ => square_pos _

theorem total_le_value (G J n k : ℕ) (R : Row) (S : Finset Row) (ξ : ℝ) :
    total S ξ ≤ value G J n k R S ξ := le_add_of_nonneg_left (energy_pos _ _ _ _)

theorem term_mono (G : ℕ) (R P : Row) {v w : ℝ} (h : v ≤ w) :
    term G v R P ≤ term G w R P :=
  square_mono (add_le_add le_rfl h)

theorem energy_image (G : ℕ) (w : ℝ) (R R' : Row) (S : Finset Row) (t z : ℕ)
    (e : (act S t z).erase R' ⊆ act (S.erase R) t z) :
    energy G w R' (act S t z) ≤ ∑ P ∈ S.erase R, term G w R' (branch t z P) := by
  refine (sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => square_pos _)).trans ?_
  exact sum_image_le_of_nonneg (f := term G w R') fun _ _ => square_pos _

theorem erase_image (S : Finset Row) (R : Row) (t z : ℕ) :
    (act S t z).erase (branch t z R) ⊆ act (S.erase R) t z := by
  intro Q q
  obtain ⟨d,h⟩ := mem_erase.mp q
  obtain ⟨P,p,rfl⟩ := mem_image.mp h
  exact act_mem (mem_erase.mpr ⟨fun e => d (congrArg (branch t z) e),p⟩) _ _

theorem finished (h : value G J n (steps n) R S ξ < (n:ℝ)^2) :
    S.card ≤ 1 := by
  by_contra! l
  have e : 0 < (S.erase R).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨P,p⟩ := card_pos.mp e
  have b : (n:ℝ)^2 ≤ term G (bar J n (steps n) S) R P := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact ((bar_last n J S).trans (le_add_of_nonneg_left
      (score_pos G ⟨P,R⟩))).trans (le_max_left _ _)
  have c : term G (bar J n (steps n) S) R P ≤ energy G (bar J n (steps n) S) R S :=
    single_le_sum (f := term G _ R) (fun _ _ => square_pos _) p
  exact h.not_ge ((b.trans c).trans (le_add_of_nonneg_right (total_pos _ _)))

end
end ConjectureLab.Collatz.LinearSync
