module

public import ConjectureLab.CollatzMinimumEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Checking minimum images with the shortcut map

A zero result counts as failure when comparing with a positive
threshold. A successful computation covers every positive source
once the cutoff inequality holds.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def trial : ℕ → ℕ → ℕ → ℕ
  | 0, d, x => if d = 0 then x else 0
  | H+1, d, x =>
    if d = 0 then x else
      2 * trial H (if x%2 = 0 then d else d-1) (shortcut x)

theorem trial_le (H d x : ℕ) : trial H d x ≤ orbit grow d x := by
  induction H generalizing d x with
  | zero =>
    cases d with
    | zero => simp [trial,orbit]
    | succ => simp [trial]
  | succ H ih =>
    rcases Nat.eq_zero_or_pos d with rfl|pd
    · simp [trial,orbit]
    have v := restore 1 x
    let i := oddSteps 1 x
    have l : i ≤ d := (oddSteps_le _ _).trans pd
    have w : orbit grow d x = 2 * orbit grow (d-i) (shortcut x) := by
      calc
        _ = orbit grow (i+(d-i)) x := by rw [Nat.add_sub_of_le l]
        _ = _ := by
          rw [grow_add,show orbit grow i x = 2^1 * shortcut x from v,grow_scale,pow_one]
    rw [trial,ite_eq_right pd.ne',w,show d-i = (if x%2 = 0 then d else d-1) by
      simp [i,oddSteps]; split <;> omega]
    exact Nat.mul_le_mul_left _ (ih _ _)

theorem checked (p : 0 < x) (u : orbit grow d x = z) (stop : z ≤ 3^d*N)
    (w : ∀ i : Fin N, 0 < i.val → z ≤ trial H d i.val) : bottom d = z := by
  rw [← u]
  exact bottom_check p (u.le.trans stop) fun i l a =>
    u.le.trans ((w ⟨i,l⟩ a).trans (trial_le H d i))

theorem image_at (t d x y : ℕ)
    (a : oddSteps t x = d) (b : orbit shortcut t x = y) :
    orbit grow d x = 2^t*y := by rw [← a,restore,b]

theorem before_switch : bottom 11 = 2^22 := by
  refine checked (x := 1) (N := 24) (H := 27) (by decide)
    (by simpa using image_at 22 11 1 1 (by decide +kernel) (by decide +kernel)) (by decide) ?_
  decide +kernel

theorem after_switch : bottom 12 = 2^16*233 := by
  refine checked (x := 27) (N := 29) (H := 29) (by decide)
    (image_at 16 12 27 233 (by decide +kernel) (by decide +kernel)) (by decide) ?_
  decide +kernel

end
end Minima
end ConjectureLab.Collatz
