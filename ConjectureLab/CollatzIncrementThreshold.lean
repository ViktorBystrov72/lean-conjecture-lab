module

public import ConjectureLab.CollatzIncrementSegments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite diagonal test at the maximum of a positive cycle
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem extend_to (u : ¬3 ∣ x) (p : Path t d x z) (l : d ≤ D) (b : 0 < D) :
    score d t x z ≤ correction D z := by
  rcases eq_or_lt_of_le l with rfl|h
  · exact largest b p
  have a := append (show 0 < D-d by omega) u p
  rw [Nat.sub_add_cancel l] at a
  exact (le_add_of_nonneg_right (mul_nonneg (gain_pos _ _).le
    (correction_bounds (by omega : 0 < D-d) u).1)).trans a

theorem blocks (l : 3072 ≤ N) : (7:ℝ)/4 < factor N ^ (N/64*32) := by
  have e : 6*N ≤ 392*(N/64) := by omega
  have a : (6:ℝ)*N ≤ 392*((N/64:ℕ):ℝ) := by exact_mod_cast e
  have b : (1:ℝ)/56 ≤ ((N/64:ℕ):ℝ) * (7/(6*N)) := by
    have p : 0 < N := by omega
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [a]
  have h : 1+(1:ℝ)/56 ≤ factor N ^ (N/64) :=
    (add_le_add le_rfl b).trans (one_add_mul_le_pow (by
      have p : 0 < N := by omega
      exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) _)
  rw [pow_mul]
  exact lt_of_lt_of_le (by norm_num : (7:ℝ)/4 < (1+1/56)^32)
    (pow_le_pow_left₀ (by norm_num) h _)

theorem Top.detect (c : Top n p N) (m : 2 < N) (b : z ∈ vertices n p) (l : N ≤ D) :
    3 * (z:ℝ) / 7 < correction D z := by
  have miss : ¬ReachesOne step N := fun h => m.not_ge (known_only (c.lap.sub c.at_top) h)
  have large : 3145728 ≤ N := Rounding.misses (t:=0) c.positive miss
  obtain ⟨x,a,t,q,f⟩ := c.segment b (N/64*32)
  have u := c.lap.unit_three a
  have g := extend_to u q (by omega : 2*(N/64*32) ≤ D) (by omega)
  have h := mul_lt_mul_of_pos_left (blocks (show 3072 ≤ N by omega))
    (mul_pos (gain_pos t (2*(N/64*32))) (unit_pos u))
  rw [score_gain] at g
  linarith only [h,f,g]

theorem cycle_maximum (a : z ∈ periodicPoints) (m : 2 < z) :
    ∃ N ≥ z, ¬3 ∣ N ∧ 3*(N:ℝ)/7 < correction N N := by
  obtain ⟨p,_,c⟩ := has_circuit a
  have h := (first_iff_lap z p).mp ⟨by omega,c.pos,c.path.1,c.least⟩
  obtain ⟨N,b,e⟩ := exists_max_image (vertices z p) id ⟨z,h.start⟩
  have g : Top z p N := ⟨h,b,e⟩
  have r := g.bound _ h.start
  exact ⟨N,r,h.unit_three b,g.detect (by omega) b le_rfl⟩

end
end ConjectureLab.Collatz.Increments
