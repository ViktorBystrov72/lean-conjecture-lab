module

public import ConjectureLab.CollatzGapDifference
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common normalization for two Collatz paths
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners Coalescence

variable {d i a b x y : ℕ}

/-- The remaining powers of 3 put the affine contributions of two
paths on a common scale, even when their odd counts differ. -/
def level (d i x : ℕ) := 3^(d-oddSteps i x) * orbit shortcut i x

def distance (d i x y : ℕ) := Nat.dist (level d i x) (level d i y)

theorem scale_gap (u : a ≤ d) (v : b ≤ d) (x y : ℕ) :
    Nat.dist (3^(d-a)*x) (3^(d-b)*y) = 3^(d-max a b) * gap a b x y := by
  rw [gap,← Nat.dist_mul_left,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
    show d-max a b+(b-a)=d-a by omega,show d-max a b+(a-b)=d-b by omega]

theorem level_iff (u : oddSteps i x ≤ d) (v : oddSteps i y ≤ d) :
    level d i x = level d i y ↔ Meet i x y := by
  rw [← zero_iff]
  have a : level d i x = level d i y ↔ distance d i x y = 0 :=
    ⟨Nat.dist_eq_zero,Nat.eq_of_dist_eq_zero⟩
  rw [a,distance,level,level,scale_gap u v,separation]
  simp

theorem tick (u : a + oddSteps 1 x ≤ d) :
    2*(3^(d-a)*x) ≤ 4*(3^(d-(a+oddSteps 1 x))*shortcut x) ∧
    4*(3^(d-(a+oddSteps 1 x))*shortcut x) ≤ 2*(3^(d-a)*x)+3^d := by
  by_cases e : x%2=0
  · have f : 2*shortcut x = x := by simp [shortcut,e]; omega
    simp only [oddSteps,e,ite_true,add_zero]
    have r : 4*(3^(d-a)*shortcut x) = 2*(3^(d-a)*x) := by
      conv => rhs; rhs; rhs; rw [← f]
      ring
    rw [r]
    exact ⟨le_rfl,Nat.le_add_right _ _⟩
  have f : 2*shortcut x = 3*x+1 := by simp [shortcut,e]; omega
  simp only [oddSteps,e,ite_false,zero_add] at u ⊢
  have r : 4*(3^(d-(a+1))*shortcut x) = 2*(3^(d-a)*x)+2*3^(d-(a+1)) := by
    rw [show d-a = d-(a+1)+1 by omega,pow_succ]
    linear_combination 2*(3^(d-(a+1)):ℕ)*f
  have l := Nat.pow_le_pow_right (show (0:ℕ) < 3 by decide)
    (show d-(a+1)+1 ≤ d by omega)
  rw [pow_succ] at l
  omega

theorem step_bound (u : oddSteps (i+1) x ≤ d) :
    2*level d i x ≤ 4*level d (i+1) x ∧
    4*level d (i+1) x ≤ 2*level d i x+3^d := by
  rw [oddSteps_add] at u
  simp only [level,oddSteps_add i 1,shortcut_orbit_add i 1]
  exact tick u

theorem contract (u : oddSteps (i+1) x ≤ d) (v : oddSteps (i+1) y ≤ d) :
    4*distance d (i+1) x y ≤ 2*distance d i x y + 3^d := by
  have := step_bound u
  have := step_bound v
  unfold distance Nat.dist
  omega

theorem initial (d x y : ℕ) : distance d 0 x y = 3^d*Nat.dist x y := by
  simp [distance,level,orbit,oddSteps,Nat.dist_mul_left]

end
end ConjectureLab.Collatz.SparseGap
