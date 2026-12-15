module

public import ConjectureLab.CollatzLinearSyncUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear bounds with no asymptotic qualification
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

open Fusion (Run)
open Coalescence (minimum minimum_le)

def constant : ℕ := 10^22*2^768

set_option exponentiation.threshold 1024 in
theorem all_sizes (p : 1 ≤ n) (l : b ≤ n) (u : r < 2^b) (v : D+1 ≤ 2^n) :
    ∃ y < 2^(constant*n), y%2^b = r ∧
      ∀ x, x ≡ y [MOD 2^(constant*n)] → Run (constant*n) x D := by
  let N := 2^768*n
  have g : n ≤ N := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have e : 2^768 ≤ N := Nat.le_mul_of_pos_right _ p
  rw [constant,mul_assoc]
  exact uniform e (l.trans g) u (v.trans (Nat.pow_le_pow_right (by decide) g))

theorem minimum_bounds (p : 1 ≤ n) :
    n ≤ minimum (2^n-1) ∧ minimum (2^n-1) ≤ constant*n := by
  have a := Nat.two_pow_pos n
  obtain ⟨y,_,_,f⟩ := all_sizes p (Nat.zero_le _) (by decide : 0 < 2^0)
    (by omega : 2^n-1+1 ≤ 2^n)
  exact ⟨minimum_lower (by omega),(minimum_le (f y (Nat.ModEq.refl _))).trans
    (oddSteps_le _ _)⟩

theorem minimum_large (p : 2^768 ≤ n) :
    n ≤ minimum (2^n-1) ∧ minimum (2^n-1) ≤ 10^22*n := by
  have a := Nat.two_pow_pos n
  obtain ⟨y,_,_,f⟩ := uniform p (Nat.zero_le _) (by decide : 0 < 2^0)
    (by omega : 2^n-1+1 ≤ 2^n)
  exact ⟨minimum_lower (by omega),(minimum_le (f y (Nat.ModEq.refl _))).trans
    (oddSteps_le _ _)⟩

end
end ConjectureLab.Collatz.LinearSync
