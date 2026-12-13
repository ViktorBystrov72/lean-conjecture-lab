module

public import ConjectureLab.CollatzMixedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing two optimal paths at their last step

Follow a shortest path at the depth with the larger slope.
Using the same last step at the other depth gives a one-sided
comparison. Squaring then bounds the distance at the target.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem last_step (pi : 0 < i) (u : ¬3 ∣ y) :
    ∃ x, ¬3 ∣ x ∧ shortcut x = y ∧
      ((x%2 = 0 ∧ best y (i+1) = best x (i+1)/2) ∨
       (x%2 ≠ 0 ∧ best y (i+1) = 3*best x i/2)) := by
  obtain ⟨z,p⟩ := cost_spec (i+1) u
  have e := p.1
  have b := p.2
  have a := oddSteps_le (cost (i+1) y) z
  rw [b] at a
  obtain ⟨t,q⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cost (i+1) y ≠ 0)
  rw [q,shortcut_orbit_add t 1] at e
  rw [q,oddSteps_add t 1] at b
  change shortcut (orbit shortcut t z) = y at e
  simp only [oddSteps,Nat.zero_add] at b
  have h := unit_target (by split at b <;> omega : 0 < oddSteps t z)
  refine ⟨_,h,e,?_⟩
  by_cases j : orbit shortcut t z % 2 = 0
  · rw [ite_eq_left j,Nat.add_zero] at b
    refine .inl ⟨j,le_antisymm ?_ ?_⟩
    · have r := gain_le (show Partners.Path t (i+1) z (orbit shortcut t z) from ⟨rfl,b⟩)
      rw [best,q,gain,pow_succ (2:ℝ),← div_div]
      exact div_le_div_of_nonneg_right r (by norm_num)
    · have r := transport h (show Partners.Path 1 0 (orbit shortcut t z) y from
        ⟨e,by simp [oddSteps,j]⟩) (i+1)
      simpa [gain,div_eq_mul_inv] using r
  · rw [ite_eq_right j,Nat.add_right_cancel_iff] at b
    refine .inr ⟨j,le_antisymm ?_ ?_⟩
    · have r := gain_le (show Partners.Path t i z (orbit shortcut t z) from ⟨rfl,b⟩)
      rw [best,q,gain,pow_succ,pow_succ (2:ℝ)]
      unfold gain at r
      field_simp at r ⊢
      linarith only [r]
    · have r := transport h (show Partners.Path 1 1 (orbit shortcut t z) y from
        ⟨e,by simp [oddSteps,j]⟩) i
      norm_num [gain] at r
      linarith only [r]

def gap (i j y : ℕ) : ℝ := (best y i - best y j)^2

def prior (y : ℕ) := (2*y-1)/3

def valid (y : ℕ) := 3*prior y+1 = 2*y ∧ ¬3 ∣ prior y

open Classical in
def oddGap (i j y : ℕ) := if valid y then gap i j (prior y) else 0

theorem gap_nonneg (i j y : ℕ) : 0 ≤ gap i j y := sq_nonneg _

theorem odd_nonneg (i j y : ℕ) : 0 ≤ oddGap i j y := by
  unfold oddGap
  split
  · exact gap_nonneg _ _ _
  · exact le_rfl

theorem one_side (pi : 0 < i) (u : ¬3 ∣ y) (h : best y (j+1) ≤ best y (i+1)) :
    4*gap (i+1) (j+1) y ≤ gap (i+1) (j+1) (2*y) + 9*oddGap i j y := by
  obtain ⟨x,v,e,(⟨p,b⟩|⟨p,b⟩)⟩ := last_step pi u
  · have q := transport v (show Partners.Path 1 0 x y from ⟨e,by simp [oddSteps,p]⟩) (j+1)
    have a : x = 2*y := by rw [shortcut,ite_eq_left p] at e; omega
    rw [← a]
    norm_num [gain] at q
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (odd_nonneg _ _ _))
    unfold gap
    rw [show (4:ℝ) = 2^2 by norm_num,← mul_pow]
    exact (sq_le_sq₀ (by linarith only [h]) (by linarith only [h,b,q])).mpr
      (by linarith only [b,q])
  · have q := transport v (show Partners.Path 1 1 x y from ⟨e,by simp [oddSteps,p]⟩) j
    have a : 3*x+1 = 2*y := by rw [shortcut,ite_eq_right p] at e; omega
    have f : prior y = x := by unfold prior; omega
    have ok : valid y := by rw [valid,f]; exact ⟨a,v⟩
    norm_num [gain] at q
    apply le_add_of_nonneg_of_le (gap_nonneg _ _ _) _
    rw [oddGap,ite_eq_left ok,f,gap,gap,show (4:ℝ) = 2^2 by norm_num,
      show (9:ℝ) = 3^2 by norm_num,← mul_pow,← mul_pow]
    exact (sq_le_sq₀ (by linarith only [h]) (by linarith only [h,b,q])).mpr
      (by linarith only [b,q])

theorem local_bound (pi : 0 < i) (pj : 0 < j) (u : ¬3 ∣ y) :
    4*gap (i+1) (j+1) y ≤ gap (i+1) (j+1) (2*y) + 9*oddGap i j y := by
  rcases le_total (best y (j+1)) (best y (i+1)) with h|h
  · exact one_side pi u h
  have rev (a b n : ℕ) : gap b a n = gap a b n := by unfold gap; ring
  have r := one_side pj u h
  rw [rev (i+1),rev (i+1),oddGap,rev i] at r
  exact r

end
end MixedSlopes
end ConjectureLab.Collatz
