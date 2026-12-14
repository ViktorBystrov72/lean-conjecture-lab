module

public import ConjectureLab.CollatzDescentExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A rational weight on each binary interval

Every surviving start in the j-th binary interval has weight
4⁻ʲ. After at least j steps, the interval contains at most
the count of slope paths of length j above the barrier.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def survivors (t j : ℕ) : Finset ℕ :=
  (range (2^j)).filter fun i => 1 < 2^j+i ∧ 2^j+i ≤ valley t (2^j+i)

def tested (t j : ℕ) : ℝ := (survivors t j).card / (4:ℝ)^j

def untested (j : ℕ) : ℝ := count j / 4^j

theorem survivor_iff :
    i ∈ survivors t j ↔ i < 2^j ∧ 1 < 2^j+i ∧ Stays t (2^j+i) := by
  simp only [survivors,mem_filter,mem_range,stays_valley]

theorem survivors_anti (j : ℕ) : Antitone (fun t => survivors t j) := by
  intro s t a i h
  obtain ⟨l,p,u⟩ := survivor_iff.mp h
  exact survivor_iff.mpr ⟨l,p,fun m b => u m (b.trans a)⟩

theorem tested_anti (j : ℕ) : Antitone (fun t => tested t j) := by
  intro s t a
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (survivors_anti j a))) (by positivity)

theorem survivors_subset (h : j ≤ t) : survivors t j ⊆ pending j (2^j) := by
  intro i e
  have b := (survivors_anti j h) e
  exact mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.2⟩

theorem tested_le (h : j ≤ t) : tested t j ≤ untested j := by
  rw [tested,untested,← pending_card (le_refl (2^j))]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (survivors_subset h)))
    (by positivity)

theorem tested_nonneg (t j : ℕ) : 0 ≤ tested t j := by unfold tested; positivity

theorem untested_lower (j : ℕ) : 1 / (4:ℝ)^j ≤ untested j :=
  div_le_div_of_nonneg_right (count_ge j) (by positivity)

theorem untested_upper (j : ℕ) : untested j ≤ (31/64)^j := by
  have r := (count_bound j).trans (pow_le_pow_left₀ rate_pos.le rate_rational.le j)
  rw [untested,show (31:ℝ)/64 = 31/16/4 by norm_num,div_pow]
  exact div_le_div_of_nonneg_right r (by positivity)

end
end Descent
end ConjectureLab.Collatz
