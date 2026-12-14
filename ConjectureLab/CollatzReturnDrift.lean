module

public import ConjectureLab.CollatzReturnAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniformly small error on late tails

At a high start the error is small for any prescribed finite
horizon. On an escaping orbit one threshold works for all horizons
from any sufficiently late time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {x t L : ℕ} {δ : ℝ}

theorem drift_lt (px : 0 < x) (b : gain t x < 1+δ*width) : driftAt t x < δ := by
  rw [driftAt,div_lt_iff₀ width_pos]
  exact (Real.log_le_sub_one_of_pos (gain_pos px t)).trans_lt (by linarith)

theorem finite_drift (p : 0 < δ) (N : ℕ) :
    ∃ B : ℕ, ∀ x ≥ B, ∀ t ≤ N, driftAt t x < δ := by
  have pos := mul_pos p width_pos
  obtain ⟨B,h⟩ := exists_nat_gt ((2:ℝ)^N/(δ*width))
  refine ⟨B,fun x high t le => ?_⟩
  have lt := (div_lt_iff₀ pos).mp (h.trans_le
    (show (B:ℝ) ≤ x by exact_mod_cast high))
  have px : 0 < x := Nat.pos_of_ne_zero (by intro e; rw [e] at lt; simp at lt; exact lt.not_ge (by positivity))
  have hi : 2^t*orbit shortcut t x ≤ 3^oddSteps t x*(x+2^N) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans ((shortcut_even_envelope t x).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide)
        ((Nat.sub_le _ _).trans le)) _)))
  have u : height t x ≤ (x:ℝ)+2^N := by
    rw [height,div_le_iff₀ (by positivity),mul_comm _ ((3:ℝ)^_)]
    exact_mod_cast hi
  apply drift_lt px
  rw [gain,div_lt_iff₀ (by positivity)]
  linarith only [lt,u]

theorem late_drift (p : 0 < δ) (inj : InjectiveOrbit x) :
    ∃ J : ℕ, ∀ i ≥ J, ∀ t, driftAt t (orbit shortcut i x) < δ := by
  have pos := mul_pos p width_pos
  obtain ⟨L,h⟩ := exists_nat_gt (1/(δ*width))
  have lt := (div_lt_iff₀ pos).mp h
  have pl : 0 < (L:ℝ) := (by positivity : (0:ℝ) < 1/(δ*width)).trans h
  obtain ⟨B,b⟩ := uniform_growth L
  obtain ⟨J,high⟩ := (injectiveOrbit_iff_escape _).mp inj (B+1)
  refine ⟨J,fun i l t => ?_⟩
  let y := orbit shortcut i x
  have py : 0 < y := (Nat.succ_pos B).trans_le (high i l)
  have low (j : ℕ) : B ≤ orbit shortcut j y := by
    unfold y
    rw [← shortcut_orbit_add]
    exact Nat.le_of_succ_le (high _ (by omega))
  have e := b y (inj.tail i) low (oddSteps t y)
  rw [restore] at e
  have aux : (L:ℝ)*gain t y ≤ L+1 := by
    rw [gain,← mul_div_assoc,div_le_iff₀ (by positivity),height,
      ← mul_div_assoc,div_le_iff₀ (by positivity),mul_assoc,mul_comm (y:ℝ)]
    exact_mod_cast e
  apply drift_lt py
  apply lt_of_mul_lt_mul_left _ pl.le
  linarith only [lt,aux]


end
end ReturnRotation
end ConjectureLab.Collatz
