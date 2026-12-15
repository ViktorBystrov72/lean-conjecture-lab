module

public import ConjectureLab.CollatzIncrementThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single depth for each target and a lower bound at first exits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

/-- The diagonal has value zero at multiples of three by convention. -/
def diagonal (z : ℕ) : ℝ := if 3 ∣ z then 0 else correction z z / z

theorem diag_eq (u : ¬3 ∣ z) : diagonal z = correction z z / z := by
  rw [diagonal,ite_eq_right u]

def portion (d z : ℕ) := if 3 ∣ z then (0:ℝ) else correction d z / z

theorem portion_eq (d : ℕ) (u : ¬3 ∣ z) : portion d z = correction d z / z :=
  ite_eq_right u

theorem portion_le (d : ℕ) (u : ¬3 ∣ z) : portion d z ≤ InverseMass.ratio z := by
  rw [portion_eq d u]
  rcases Nat.eq_zero_or_pos d with rfl|l
  · simp only [correction,↓reduceIte,zero_div,InverseMass.ratio]
    exact div_nonneg (total_pos u).le (by positivity)
  have a := finite_mass u l
  have b := correction_bounds l u
  rw [InverseMass.ratio,div_le_div_iff₀ (unit_pos u) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (unit_pos u).le,
    mul_nonneg b.1 (unit_pos u).le,b.2.le]

theorem diag_nonneg (z : ℕ) : 0 ≤ diagonal z := by
  unfold diagonal
  split
  · exact le_rfl
  next u => exact div_nonneg (correction_bounds (by omega : 0 < z) u).1 (unit_pos u).le

theorem diag_upper (u : ¬3 ∣ z) : diagonal z ≤ InverseMass.ratio z :=
  portion_le z u

theorem diag_cycle (e : 3/7 < diagonal z) : z ∈ periodicPoints := by
  by_cases u : 3 ∣ z
  · rw [diagonal,ite_eq_left u] at e
    norm_num at e
  rw [diag_eq u,lt_div_iff₀ (unit_pos u)] at e
  exact (cycle_test u).mpr ⟨z,by linarith only [e]⟩

theorem cycle_diagonal (h : z ∈ periodicPoints) (m : 2 < z) :
    ∃ N ≥ z, 3/7 < diagonal N := by
  obtain ⟨N,b,u,e⟩ := cycle_maximum h m
  exact ⟨N,b,by rw [diag_eq u,lt_div_iff₀ (unit_pos u)]; linarith only [e]⟩

theorem initial_credit (u : ¬3 ∣ x) (l : 0 < d) : 1/16 ≤ correction d x := by
  obtain ⟨_,v,p,b⟩ := unit_credit u
  exact b.trans (extend_to v p l l)

theorem early_path (u : ¬3 ∣ x) (p : Path t d x z) (l : d < D) :
    (z:ℝ) ≤ 16*x*correction D z := by
  have a := append (show 0 < D-d by omega) u p
  rw [Nat.sub_add_cancel l.le,score_gain] at a
  have b := mul_le_mul_of_nonneg_left (initial_credit u (show 0 < D-d by omega)) (gain_pos t d).le
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have f : 0 ≤ 16*(x:ℝ)-1 := by linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left a (unit_pos u).le,
    mul_le_mul_of_nonneg_left b (unit_pos u).le,mul_le_mul_of_nonneg_left (gain_bound p) f]

theorem diag_path (u : ¬3 ∣ x) (p : Path t d x z) (l : d < z) :
    1/(16*x) ≤ diagonal z := by
  have h : ¬3 ∣ z := p.1 ▸ unit_orbit u t
  rw [diag_eq h,div_le_div_iff₀ (by have := unit_pos u; positivity) (unit_pos h),
    one_mul,mul_comm (correction z z)]
  exact early_path u p l

end
end ConjectureLab.Collatz.Increments
