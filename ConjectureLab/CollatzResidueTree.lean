module

public import ConjectureLab.CollatzResidueAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A rounded integer upper sum for the mean potential
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def tree : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,F => F
  | k+1,F => averageStep (tree k F)

theorem tree_step (k : ℕ) (F : ℝ → ℝ) :
    tree k (averageStep F) = tree (k+1) F := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tree,ih]; rfl

theorem mean_tree (k : ℕ) (F : ℝ → ℝ) :
    mean k F = tree k F 2 := by
  induction k generalizing F with
  | zero => simp [mean,offset,tree]
  | succ k ih => rw [mean_step,ih,tree_step]

/-- Round each leaf upwards, with an extra unit in the divisible case. -/
def upper : ℕ → ℕ → ℕ → ℕ
  | 0,n,d => 1350000*d / (n+2*d) + 1
  | k+1,n,d => upper k (2*n) d + upper k (max (6*d) (2*n-d)) (3*d)

theorem back_frac (p : 0 < d) (h : 2*d ≤ n) :
    back ((n:ℝ)/d) = (↑(max (6*d) (2*n-d) : ℕ) : ℝ) / (3*d) := by
  have u : d ≤ 2*n := by omega
  unfold back
  rw [Nat.cast_max,Nat.cast_sub u,← max_div_div_right (by positivity : (0:ℝ) ≤ 3*d)]
  push_cast
  congr 1 <;> field_simp
  ring

theorem upper_base (n d : ℕ) (p : 0 < d) :
    potential ((n:ℝ)/d) * 100000 ≤ upper 0 n d := by
  have k := Nat.div_add_mod (1350000*d) (n+2*d)
  have g := Nat.mod_lt (1350000*d) (show 0 < n+2*d by omega)
  have e : 1350000*d ≤ (n+2*d)*(1350000*d/(n+2*d)+1) := by
    rw [Nat.mul_succ]; omega
  have z : (1350000:ℝ)*d ≤ (n+2*(d:ℝ))*(upper 0 n d) := by
    rw [upper]
    exact_mod_cast e
  rw [potential,show 2*((n:ℝ)/d)+4 = (2*(n+2*(d:ℝ)))/d by field_simp; ring]
  field_simp
  linarith only [z]

theorem upper_spec (k : ℕ) (p : 0 < d) (h : 2*d ≤ n) :
    tree k potential ((n:ℝ)/d) * 100000 * 2^k ≤ upper k n d := by
  induction k generalizing n d with
  | zero => simpa only [tree,pow_zero,mul_one] using upper_base n d p
  | succ k ih =>
    have a := ih (n:=2*n) p (by omega)
    have b := ih (n:=max (6*d) (2*n-d)) (d:=3*d) (by omega) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat, mul_div_assoc] at a
    rw [Nat.cast_mul,Nat.cast_ofNat,← back_frac p h] at b
    rw [tree,averageStep,pow_succ,upper,Nat.cast_add]
    linarith only [a,b]

theorem mean_upper (h : upper k 2 1 ≤ n * 2^k) :
    mean k potential ≤ (n:ℝ)/100000 := by
  have l := upper_spec k (n:=2) (d:=1) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at l
  have a : (upper k 2 1 : ℝ) ≤ (n:ℝ)*2^k := by exact_mod_cast h
  rw [mean_tree,le_div_iff₀ (by norm_num)]
  exact le_of_mul_le_mul_right (l.trans a) (by positivity : (0:ℝ)<2^k)

end
end ResidueBounds
end ConjectureLab.Collatz
