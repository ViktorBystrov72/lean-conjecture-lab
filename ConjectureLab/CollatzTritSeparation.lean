module

public import ConjectureLab.CollatzTritFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nineteen successive large inputs are multiplicatively separated
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

theorem small_gap (l : 0 < t) (h : t < 19) (d : ℕ) :
    52/1000 ≤ gap t d ∨ gap t d ≤ -(52/1000) := by
  have r : 5200+109862*d ≤ 69314*t ∨ 5200+69315*t ≤ 109861*d := by
    by_cases e : 8*d ≤ 5*t
    · have : 19*d+1 ≤ 12*t := by omega
      left
      omega
    right
    have : 12*t+1 ≤ 19*d := by omega
    omega
  unfold gap
  rcases r with a|a
  · have e : (5200:ℝ)+109862*d ≤ 69314*t := by exact_mod_cast a
    left
    linarith only [e,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg d),
      Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) t]
  have e : (5200:ℝ)+69315*t ≤ 109861*d := by exact_mod_cast a
  right
  linarith only [e,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left log_three_gt_d9.le (Nat.cast_nonneg d),
    Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) t]

theorem far (p : 0 < x) (q : 0 < y) (e : 2/39 ≤ log x - log y) :
    41/(x:ℝ) ≤ 39/y := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < x/y)
  rw [log_div (by positivity) (by positivity)] at h
  have v : (41:ℝ)/39 ≤ x/y := by linarith only [h,e]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at v ⊢
  linarith only [v]

theorem reciprocal_pair (l : 0 < t) (h : t < 19)
    (a : ∀ i < t, 3145728 ≤ orbit shortcut i x) :
    41/(x:ℝ) ≤ 39/orbit shortcut t x ∨ 41/(orbit shortcut t x:ℝ) ≤ 39/x := by
  have p : 0 < x := lt_of_lt_of_le (by decide : 0 < 3145728) (a 0 l)
  have b := price (by decide : 0 < 3145728) a
  have v : (t:ℝ) ≤ 18 := by exact_mod_cast (by omega : t ≤ 18)
  have e := error_nonneg p t
  rw [error_gap] at b e
  push_cast at b
  rcases small_gap l h (oddSteps t x) with c|c
  · exact .inl (far p (shortcut_positive p _) (by linarith only [b,c,v]))
  exact .inr (far (shortcut_positive p _) p (by linarith only [e,c]))

def reciprocal (x i : ℕ) : ℝ := 1 / (orbit shortcut i x : ℝ)

theorem separated (h : ∀ i < 19, 3145728 ≤ orbit shortcut i x)
    {i j : ℕ} (u : i < j) (l : j < 19) :
    reciprocal x i ≤ 39/41 * reciprocal x j ∨ reciprocal x j ≤ 39/41 * reciprocal x i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u.le
  have a : ∀ r < k, 3145728 ≤ orbit shortcut r (orbit shortcut i x) := by
    intro r g
    rw [← shortcut_orbit_add]
    exact h _ (by omega)
  have v := reciprocal_pair (by omega : 0 < k) (by omega) a
  rw [← shortcut_orbit_add] at v
  simp only [reciprocal,div_eq_mul_inv] at v ⊢
  rcases v with v|v
  · left; linarith only [v]
  right; linarith only [v]

end
end ConjectureLab.Collatz.LeadTrit
