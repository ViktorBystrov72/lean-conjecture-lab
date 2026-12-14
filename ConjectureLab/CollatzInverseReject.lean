module

public import ConjectureLab.CollatzInverseEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite exclusions for equality in the cycle estimate

A faster path with the same odd count rules out an entire class
of low binary blocks. The special block of length 44 follows the
known cycle 22 times. Its faster visitor starts at 251.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem skip (p : Path t d x y) (a : Path r d z y) (l : r < t) (w : ℕ) :
    ¬Primitive (2^t*w+x) := by
  intro pr
  have hd : 0 < d := by
    by_contra! zero
    have e := Frontier.image_of_path p
    rw [show d=0 by omega,orbit] at e
    have dv : 2 ∣ x := e.symm ▸ dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow 2 (by omega : 1 ≤ t)) _
    exact pr.odd (dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 1 ≤ t)) _) dv)
  have target (i v : ℕ) (q : Path i d v y) :
      Path i d (2^i*w+v) (3^d*w+y) := by
    unfold Partners.Path
    rw [orbit_shortcut_affine,oddSteps_affine,q.1,q.2]
    exact ⟨rfl,rfl⟩
  have q := target t x p
  have u : ¬3 ∣ (3^d*w+y) := q.1 ▸ unit_target (hd.trans_eq q.2.symm)
  have b := (optimal pr u q).symm.trans_le (cost_le (target r z a))
  omega

set_option maxRecDepth 4096 in
theorem short_visit : Path 43 22 251 1 := by unfold Partners.Path; decide +kernel

theorem skip_ones (w : ℕ) : ¬Primitive (2^44*w+1) :=
  skip (show Path 44 22 1 1 by unfold Partners.Path; decide +kernel) short_visit (by decide) w

theorem skip_five (w : ℕ) : ¬Primitive (2^3*w+5) :=
  skip (show Path 3 1 5 2 by unfold Partners.Path; decide +kernel)
    (show Path 1 1 1 2 by unfold Partners.Path; decide +kernel) (by decide) w

theorem primitive_gap (a : Primitive x) (h : Path t 1 x y) : t ≤ 2 := by
  have u := unit_target (show 0 < oddSteps t x by rw [h.2]; decide)
  rw [h.1] at u
  rw [← optimal a u h,← Frontier.worst_one]
  exact cost_bound _ u

theorem strict_cycle (pos : 0 < y) (per : y ∈ Periods.periodicPoints)
    (atStep : orbit shortcut i y = x)
    (block : x%8=5 ∨ x%2^44=1) : 3*(y : ℝ)+1 < total y := by
  refine lt_of_le_of_ne (cycle_mass (cycle_unit pos per) per) fun e => ?_
  have h := (cycle_equality pos per).mp e.symm i
  rw [atStep] at h
  rcases block with a|a
  · have p := h (by omega)
    apply skip_five (x/8)
    rwa [show 2^3 = (8:ℕ) by decide,← a,Nat.div_add_mod]
  · have odd : x%2=1 := by omega
    apply skip_ones (x/2^44)
    rw [← a,Nat.div_add_mod]
    exact h odd

end
end InverseMass
end ConjectureLab.Collatz
