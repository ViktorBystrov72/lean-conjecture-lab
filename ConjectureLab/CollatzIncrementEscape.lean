module

public import ConjectureLab.CollatzIncrementForced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every sufficiently late edge on escape is forced at all large enough depths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem score_short {c : ℝ} (p : 0 < n) (l : 16*n < z) (f : c < 1/(32*n)) :
    16*(n:ℝ)*(1/2+c*z) < z := by
  have a : 0 < (n:ℝ) := by exact_mod_cast p
  have h : 16*(n:ℝ) < z := by exact_mod_cast l
  rw [lt_div_iff₀ (by positivity)] at f
  linarith only [h,mul_lt_mul_of_pos_right f (by linarith : 0 < (z:ℝ))]

theorem force_edge (u : ¬3 ∣ n) (a : InjectiveOrbit n)
    (b : ∀ y, shortcut y = orbit shortcut (i+1) n →
      y ≠ orbit shortcut i n → InverseMass.Floor (32^k) y)
    (h : 16*n < orbit shortcut (i+1) n)
    (f : 2600*(243/256:ℝ)^k < 1/(32*n)) (l : oddSteps (i+1) n < D) :
    Forces (orbit shortcut i n) D := by
  intro x t q
  have eq : shortcut (orbit shortcut i n) = orbit shortcut (i+1) n := by
    rw [shortcut_orbit_add i 1]; rfl
  rw [eq] at q
  have r := (last_count q.path rfl).1
  have v : orbit shortcut t x ∉ periodicPoints := by
    intro per
    apply off_cycle (a.tail (i+1))
    rw [← r]
    exact periodic_track.1 per
  by_contra ne
  have w := score_floor (show Path t (oddSteps t x) x (orbit shortcut t x) from ⟨rfl,rfl⟩)
    v (b _ r ne)
  have c := last_score q.path rfl (by positivity) w
  have g := early_path u (show Path (i+1) (oddSteps (i+1) n) n (orbit shortcut (i+1) n)
    from ⟨rfl,rfl⟩) l
  rw [correction_eq q] at g
  exact (score_short (by omega : 0 < n) h f).not_ge
    (g.trans (mul_le_mul_of_nonneg_left c (by positivity)))

theorem escape_forces (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    ∃ b, ∀ i ≥ b, ∀ D > oddSteps (i+1) n, Forces (orbit shortcut i n) D := by
  have p := unit_pos u
  obtain ⟨k,f⟩ := choose_floor (by positivity : (0:ℝ) < 1/(32*n))
  obtain ⟨B,h⟩ := detour_floor a (32^k)
  obtain ⟨j,g⟩ := (injectiveOrbit_iff_escape n).mp a (16*n+1)
  exact ⟨max B j,fun i l D w =>
    force_edge u a (h i (by omega)) (g _ (by omega)) f w⟩

end
end ConjectureLab.Collatz.Increments
