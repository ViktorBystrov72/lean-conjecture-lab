module

public import ConjectureLab.CollatzLinearSyncMinimum
public import ConjectureLab.CollatzRouteWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attaching a ternary inverse path at a linear seed size
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

open Route (readout readout_pow readout_min)

theorem scale_width (A n : ℕ) :
    readout (A*n) ≤ (readout A+5)*readout n := by
  have a : A*n < 2^(readout A+readout n) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (readout_pow A) (readout_pow n)
  have c : (A*n).log2 ≤ readout A+readout n := by
    rcases Nat.eq_zero_or_pos (A*n) with u|u
    · rw [u]; simp
    exact le_of_not_gt fun g => a.not_ge
      ((Nat.pow_le_pow_right (by decide) g.le).trans (Nat.log2_self_le u.ne'))
  have h := readout_min n
  rw [add_mul]
  have b : readout A ≤ readout A*readout n := Nat.le_mul_of_pos_right _ (by omega)
  change (A*n).log2+4 ≤ _
  omega

theorem scale_time (C A J n : ℕ) :
    C*readout (A*n)^J*(A*n) ≤ C*(readout A+5)^J*A*n*readout n^J := by
  calc
    _ ≤ C*((readout A+5)*readout n)^J*(A*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale_width A n) _))
    _ = _ := by rw [mul_pow]; ring

theorem seed (p : 1 ≤ n) : n ≤ constant*n ∧ 128 ≤ constant*n ∧ Route.Ready n (constant*n) := by
  have a : 128 ≤ constant := by
    unfold constant
    have := Nat.two_pow_pos 768
    omega
  have g : n ≤ constant*n := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨g,a.trans (Nat.le_mul_of_pos_right _ p),?_⟩
  intro r u
  obtain ⟨x,_,l,f⟩ := all_sizes p le_rfl u (by have := Nat.two_pow_pos n; omega :
    2^n-1+1 ≤ 2^n)
  obtain ⟨y,h,j,w⟩ := set_counts (f x (Nat.ModEq.refl _)) le_rfl le_rfl
  exact ⟨y,h,Eq.trans (j.of_dvd (pow_dvd_pow 2 g)) l,w y (Nat.ModEq.refl _)⟩

theorem overhead (A : ℕ) :
    ∃ C J : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ H, A*H ≤ C*n*readout n^J ∧ Route.Threshold n H := by
  obtain ⟨C,J,g⟩ := Route.budgets
  obtain ⟨K,h⟩ := Route.threshold
  refine ⟨A*(K+2+C)*(readout constant+5)^J*constant,J,?_⟩
  intro n a
  obtain ⟨l,b,f⟩ := seed a
  obtain ⟨d,t,c,r⟩ := g _ b
  exact ⟨_,(Route.scaled_cost (a.trans l) c K A).trans (scale_time _ _ _ _),h l f r⟩

end
end ConjectureLab.Collatz.LinearSync
