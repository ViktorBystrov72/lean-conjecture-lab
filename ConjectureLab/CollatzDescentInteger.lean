module

public import ConjectureLab.CollatzDescentDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integer arithmetic for the rational test

Scale by 64^N. Every denominator of a tested or untested
block divides this power. The last term then has numerator
twice 31^N.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def population (k t j : ℕ) : ℕ :=
  if j < k then (survivors t j).card else (pending j (2^j)).card

def units (k n t : ℕ) : ℕ :=
  (∑ j ∈ range n, population k t j * 4^(3*n-j)) + 2*31^n

theorem band_value (k t j : ℕ) : band k t j = population k t j / (4:ℝ)^j := by
  unfold band population
  split
  · rfl
  rw [pending_card le_rfl,untested]

theorem band_units (h : j < n) (k t : ℕ) :
    band k t j * 64^n = (population k t j:ℝ) * 4^(3*n-j) := by
  have a : (64:ℝ)^n = 4^j * 4^(3*n-j) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega : j ≤ 3*n),pow_mul]
    norm_num
  rw [band_value,a,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem score_units (k n t : ℕ) : score k n t * 64^n = (units k n t:ℝ) := by
  rw [score,add_mul,sum_mul,envelope,units]
  push_cast
  refine congrArg₂ (· + ·) (sum_congr rfl fun j h => band_units (mem_range.mp h) k t) ?_
  rw [div_pow,mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem units_iff (k n t b : ℕ) :
    units k n t * 4^b < 64^n ↔ score k n t < 1 / (4:ℝ)^b := by
  rw [lt_div_iff₀ (by positivity),← mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 64^n),
    mul_right_comm,score_units,one_mul]
  exact_mod_cast Iff.rfl

theorem integer_certificate (h : units k n t * 4^b < 64^n)
    (p : 0 < x) (l : x < 2^(b+1)) : ReachesOne step x :=
  score_certificate ((units_iff k n t b).mp h) p l

theorem integer_iff : CollatzConjecture ↔ ∀ b : ℕ, ∃ n, units n n n * 4^b < 64^n := by
  constructor
  · intro c b
    obtain ⟨n,h⟩ := ((diagonal_iff.mp c).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < 1/4^b))).exists
    exact ⟨n,(units_iff n n n b).mpr h⟩
  intro h x p
  obtain ⟨n,a⟩ := h (Nat.log 2 x)
  exact integer_certificate a p (Nat.lt_pow_succ_log_self (by decide) x)

end
end Descent
end ConjectureLab.Collatz
