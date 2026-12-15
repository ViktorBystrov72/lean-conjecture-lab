module

public import ConjectureLab.CollatzDyadicMinCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponentially small proportion of surviving odd starts
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw InverseMass

theorem density_nonneg (d : ℕ) : 0 ≤ density d :=
  sum_nonneg fun _ _ => by positivity

theorem density_le (h : 0 < d) : density d ≤ mean d := by
  rw [density,mean,avg,sum_div]
  refine sum_le_sum fun v u => ?_
  have a := (code h u).reduce h
  rw [anchor_mod (mem_range.mp (mem_filter.mp u).1)] at a
  have g := gain_le a.path
  rw [id_eq,le_div_iff₀ (by positivity),one_div,mul_comm,← div_eq_mul_inv]
  exact g

theorem exponential (h : 0 < d) : density d ≤ 2*((99/100:ℝ)^2)^d :=
  (density_le h).trans (mean_bound h)

theorem summable : Summable density := by
  refine Summable.of_nonneg_of_le density_nonneg ?_ mean_summable
  intro d
  rcases Nat.eq_zero_or_pos d with rfl|h
  · have e : units 0 = ∅ := by unfold units; decide +kernel
    simp [density,mean,avg,e]
  exact density_le h

theorem limit : Tendsto density atTop (nhds 0) :=
  summable.tendsto_atTop_zero

theorem antitone (h : 0 < d) (l : d ≤ j) : density j ≤ density d := by
  let k := 4*j
  have a : survivors j (2^(k+1)) ⊆ survivors d (2^(k+1)) := by
    intro x b
    obtain ⟨p,o,g⟩ := mem_survivors.mp b
    exact mem_survivors.mpr ⟨p,o,fun z => g (z.later (by omega) l)⟩
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^k)).mp
  rw [← probability (h.trans_le l) le_rfl,← probability h (Nat.mul_le_mul_left 4 l)]
  exact_mod_cast card_le_card a

end
end ConjectureLab.Collatz.DyadicMin
