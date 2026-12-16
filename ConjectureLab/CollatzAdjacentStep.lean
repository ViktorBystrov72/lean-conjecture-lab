module

public import ConjectureLab.CollatzAdjacentTangent
public import ConjectureLab.CollatzHeightRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A compulsory difference between adjacent 45-window scores

The reciprocal ratio lies on one side or the other of a gap around 1.
The two sides admit the same affine lower bound on the absolute change.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Adjacent

noncomputable section
open Finset Real

variable {Y T : ℕ → ℕ} {R : ℝ} {n : ℕ}

def weight (R : ℝ) (Y : ℕ → ℕ) (i : ℕ) : ℝ := R / (Y i:ℝ)

theorem ratio (r : Run Y T) (h : ∀ i, 2^71 ≤ Y i) :
    2000 * Y 0 ≤ 1599 * Y 45 ∨ 799 * Y 45 ≤ 500 * Y 0 := by
  obtain ⟨l,u⟩ := r.window (by decide : 45 ≤ 93) (fun i _ => h i)
  rcases le_or_gt (T 45) 71 with v|v
  · left
    have a := Nat.mul_le_mul_right (Y 45)
      (Nat.pow_le_pow_right (by decide : 0 < 2) v)
    linarith only [a,l,Nat.zero_le (Y 45)]
  right
  have a := Nat.mul_le_mul_right (Y 45) (Nat.mul_le_mul_left (10^15)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 72 ≤ T 45 from v)))
  linarith only [a,u,Nat.zero_le (Y 0)]

theorem variation (r : Run Y T) (h : ∀ i, 2^71 ≤ Y i) (p : 0 ≤ R) (i : ℕ) :
    1501/5000 * weight R Y i + 199/400 * (weight R Y (i+45) - weight R Y i) ≤
      |weight R Y (i+45) - weight R Y i| := by
  have a : (0:ℝ) < Y i := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (h i))
  have b : (0:ℝ) < Y (i+45) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (h (i+45)))
  have w : 0 ≤ weight R Y i := div_nonneg p a.le
  have v := ratio (r.shift i) (fun j => h (i+j))
  simp only [Nat.add_zero] at v
  rcases v with v|v
  · have q : (2000:ℝ) * Y i ≤ 1599 * Y (i+45) := by exact_mod_cast v
    have z : 2000 * weight R Y (i+45) ≤ 1599 * weight R Y i := by
      rw [weight,weight,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ b a]
      linarith only [mul_le_mul_of_nonneg_left q p]
    linarith only [z,w,neg_le_abs (weight R Y (i+45) - weight R Y i)]
  have q : (799:ℝ) * Y (i+45) ≤ 500 * Y i := by exact_mod_cast v
  have z : 799 * weight R Y i ≤ 500 * weight R Y (i+45) := by
    rw [weight,weight,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ a b]
    linarith only [mul_le_mul_of_nonneg_left q p]
  linarith only [z,w,le_abs_self (weight R Y (i+45) - weight R Y i)]

/-- This estimate has no fixed period, simplicity or minimum-attainment condition. -/
theorem reciprocal (r : Run Y T) (h : ∀ i, 2^71 ≤ Y i) (s : Function.Periodic Y n)
    (p : 0 ≤ R) {a t : ℝ} (q : 0 ≤ t)
    (b : ∑ i ∈ range n, exp (t * (window 45 (weight R Y) i - a)) ≤ n) :
    t * ((45+1501/30000) * (∑ i ∈ range n, weight R Y i) - n*a) ≤ n*cost := by
  have f : Function.Periodic (weight R Y) n := by
    intro i
    simp only [weight,s i]
  have c := score f q (variation r h p) b
  push_cast at c
  linarith only [c]

end
end ConjectureLab.Collatz.Returns.Adjacent
