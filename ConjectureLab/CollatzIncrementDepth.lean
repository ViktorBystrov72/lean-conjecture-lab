module

public import ConjectureLab.CollatzIncrementOffset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on both sides of the moving odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def relative (n i d : ℕ) : ℝ := correction d (orbit shortcut i n) / orbit shortcut i n

theorem relative_nonneg (u : ¬3 ∣ orbit shortcut i n) (d : ℕ) :
    0 ≤ relative n i d := by
  rcases Nat.eq_zero_or_pos d with rfl|l
  · simp [relative,correction]
  exact div_nonneg (correction_bounds l u).1 (unit_pos u).le

theorem score_small (p : Path t d x y) (h : m*orbit grow d x ≤ (m+1)*(3^d*x)) :
    (m+1:ℝ)*score d t x y ≤ y := by
  rw [image_of_path p] at h
  have a : (m:ℝ)*(2^t*y) ≤ (m+1)*(3^d*x) := by exact_mod_cast h
  rw [score]
  field_simp
  linarith only [a]

theorem deficit_bound (a : InjectiveOrbit n) (m : ℕ) :
    ∃ K, ∀ i d, d+K ≤ oddSteps i n → relative n i d ≤ 1/(m+1:ℝ) := by
  obtain ⟨B,b⟩ := uniform_growth m
  obtain ⟨K,f⟩ := offset_floor a B
  refine ⟨K,fun i d l => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl|r
  · simp only [relative,correction,↓reduceIte,zero_div]
    positivity
  have u := unit_target (show 0 < oddSteps i n by omega)
  obtain ⟨x,q⟩ := opt_at r u
  have e : Offset n (oddSteps i n-d) x :=
    ⟨i,_,q.path.1.symm,by rw [q.path.2]; omega⟩
  have g := b x (e.injective a) (f _ (by omega) _ e) d
  rw [relative,correction_eq q,div_le_div_iff₀ (unit_pos u) (by positivity),
    one_mul,mul_comm]
  exact score_small q.path g

theorem bounded_deficit (p : 0 < n) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ B, ∀ i ≥ B, ∀ d, oddSteps i n ≤ d+k → c ≤ relative n i d := by
  obtain ⟨B,f⟩ := odd_clock p (k+1)
  have u := unit_target (show 0 < oddSteps B n by omega)
  have h := unit_pos u
  refine ⟨1/(16*orbit shortcut B n),by positivity,B,fun i l d r => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [oddSteps_add B,f] at r
  rw [relative,shortcut_orbit_add B,div_le_div_iff₀ (by positivity)
    (unit_pos (unit_orbit u s)),one_mul,mul_comm (correction _ _)]
  exact early_path u (show Path s (oddSteps s (orbit shortcut B n)) (orbit shortcut B n)
    (orbit shortcut s (orbit shortcut B n)) from ⟨rfl,rfl⟩) (by omega)

end
end ConjectureLab.Collatz.Increments
