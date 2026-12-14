module

public import ConjectureLab.CollatzCurveGap
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A logarithmic radical inequality as an external parameter

Keep the numerical threshold symbolic. The applications use only
the positive integer inequality for eta equal to the reciprocal of
an integer greater than two. No external proof is imported.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H : ℕ}

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

def height (η : ℝ) : ℕ :=
  2 ^ ((2 ^ ((2 ^ ⌈64000 / η⌉₊ : ℕ) ^ 50) : ℕ) ^ 3)

def cutoff (m : ℕ) : ℕ := 3 ^ height ((m:ℝ)⁻¹)

def LogInput : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (height η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (rad (a*b*c))

/-- Only the large side of the cutoff will require the external input. -/
def RadicalBound (m L : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a+b = c → Nat.Coprime a b → L ≤ c →
    c^m ≤ (rad (a*b*c))^m*c

theorem cutoff_eq (m : ℕ) :
    cutoff m = 3 ^ (2 ^ ((2 ^ ((2 ^ (64000*m) : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) := by
  have e : (64000:ℝ) / (m:ℝ)⁻¹ = (↑(64000*m:ℕ):ℝ) := by
    rw [div_inv_eq_mul]
    push_cast
    rfl
  rw [cutoff,height,e,Nat.ceil_natCast]

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := Nat.pow_pos (by decide : 0 < 3)

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ mem => Nat.pos_of_mem_primeFactors mem)

theorem log_cutoff (ge : cutoff m ≤ c) :
    (height ((m:ℝ)⁻¹) : ℝ) ≤ Real.log c := by
  have t := Real.log_le_log (by positivity : (0:ℝ) < (3:ℝ)^height ((m:ℝ)⁻¹))
    (show (3:ℝ)^height ((m:ℝ)⁻¹) ≤ c by exact_mod_cast ge)
  rw [Real.log_pow] at t
  exact (le_mul_of_one_le_right (by positivity) CurveBounds.log_three.le).trans t

theorem LogInput.bound (f : LogInput) (hm : 3 ≤ m) : RadicalBound m (cutoff m) := by
  intro a b c ha hb eq cop ge
  have pc : 0 < c := by omega
  have pm : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have small : (m:ℝ)⁻¹ < 1 / 2 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 2 < m))
  have l := f _ (by positivity) small a b c ha hb eq cop (log_cutoff ge)
  have r := rad_pos (a*b*c)
  have z := mul_le_mul_of_nonneg_left l.le pm.le
  rw [← mul_assoc,mul_sub,mul_one,mul_inv_cancel₀ pm.ne'] at z
  have le : (c:ℝ)^m ≤ (rad (a*b*c):ℝ)^m * c := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    linarith only [z]
  exact_mod_cast le

end
end ABC
end ConjectureLab.Collatz
