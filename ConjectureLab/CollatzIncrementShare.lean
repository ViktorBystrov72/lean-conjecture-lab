module

public import ConjectureLab.CollatzIncrementCycles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limiting fraction is nondecreasing along forward paths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def share (z : ℕ) := ceiling z / (z:ℝ)

theorem unit_pos (u : ¬3 ∣ z) : 0 < (z:ℝ) :=
  by exact_mod_cast (by omega : 0 < z)

theorem share_bounds (u : ¬3 ∣ z) : 1/(16*z) ≤ share z ∧ share z ≤ 1 := by
  rw [share,div_mul_eq_div_div,div_le_one (unit_pos u)]
  exact ⟨div_le_div_of_nonneg_right (lower u) (unit_pos u).le,(ceiling_bounds u).2⟩

theorem share_mono (u : ¬3 ∣ y) (p : Path t d y z) : share y ≤ share z := by
  have v : ¬3 ∣ z := p.1 ▸ unit_orbit u t
  have a := mul_le_mul_of_nonneg_right (residual_path u p) (unit_pos u).le
  have b := mul_le_mul_of_nonneg_right (gain_bound p) (residual_nonneg u)
  rw [share,share,div_le_div_iff₀ (unit_pos u) (unit_pos v)]
  unfold residual at a b
  linarith only [a,b]

theorem ancestor_lower (u : ¬3 ∣ z) (p : orbit shortcut t x = z) :
    1 ≤ 32*x*share z := by
  obtain ⟨y,b,v,j,h⟩ := unit_start p u
  have a := (share_bounds v).1.trans
    (share_mono v (show Path j (oddSteps j y) y z from ⟨h,rfl⟩))
  have py := unit_pos v
  have e : (y:ℝ) ≤ 2*x := by exact_mod_cast b
  have q : 0 ≤ share z := (by positivity : (0:ℝ) ≤ 1/(16*y)).trans a
  rw [div_le_iff₀ (by positivity)] at a
  linarith only [a,mul_le_mul_of_nonneg_right e q]

theorem finite_mass (u : ¬3 ∣ z) (l : 0 < d) :
    3 * correction d z ≤ total z - 1 := by
  obtain ⟨y,p⟩ := opt_at l u
  have m := (losses p.path).1
  rw [InverseMass.loss] at m
  have b : part z d ≤ total z - 1 :=
    ge_of_tendsto (part_limit u) ((eventually_ge_atTop d).mono fun _ h => part_mono z h)
  rw [correction_eq p,score_gain]
  linarith only [m,b]

theorem ceiling_mass (u : ¬3 ∣ z) : 3 * ceiling z ≤ total z - 1 :=
  le_of_tendsto ((correction_limit u).const_mul 3)
    ((eventually_gt_atTop 0).mono fun _ l => finite_mass u l)

theorem share_le (u : ¬3 ∣ z) : share z ≤ ratio z := by
  have e : 1 ≤ (z:ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  rw [share,InverseMass.ratio,div_le_div_iff₀ (unit_pos u) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (ceiling_mass u) (unit_pos u).le,
    mul_le_mul_of_nonneg_right e (ceiling_bounds u).1, (ceiling_bounds u).1,unit_pos u]

theorem share_small (u : ¬3 ∣ z) (h : z ∉ periodicPoints) (a : Floor (32^k) z) :
    share z ≤ 2600*(243/256:ℝ)^k / 3 := by
  rw [share,div_le_iff₀ (unit_pos u)]
  linarith only [ceiling_mass u,transient_total u h a]

end
end ConjectureLab.Collatz.Increments
