import ConjectureLab.CollatzEscape
import ConjectureLab.CollatzGreen
import ConjectureLab.CollatzDyadic
import ConjectureLab.CollatzCylinders
import ConjectureLab.CollatzRunSparsity
import Mathlib.Tactic.NormNum

/-! Concrete examples and an axiom audit for the structural results. -/

open ConjectureLab.Collatz

/-- Test an actual ordered pair, including divisibility and the length
of the odd run. The third parameter is a difference of shortcut times. -/
private def Visit (v k L n m : Nat) : Prop :=
  2 ^ k ∣ n + 1 ∧ 3 ^ v ∣ n ∧ 0 < m ∧ m < n ∧
    orbit shortcut (L + k) m = orbit shortcut k n

example : Visit 1 1 9 273 191 := by unfold Visit; decide +kernel
example : Visit 1 1 9 1048575 736447 := by unfold Visit; decide +kernel

set_option maxRecDepth 4096 in
example : Visit 36 1 79 2129916271141077759560169 1793368151148102731038719 := by
  unfold Visit
  decide +kernel

set_option maxRecDepth 4096 in
example : Visit 36 2 74 197027876902653073144611 139974325972545681162239 := by
  unfold Visit
  decide +kernel

set_option maxRecDepth 4096 in
example : Visit 40 1 82 11081578331610340975894689 8293847003860964673961983 := by
  unfold Visit
  decide +kernel

#print axioms collatz_of_smaller_meetings
#print axioms meeting_odd_run_cost
#print axioms meeting_odd_run_blocks
#print axioms unbounded_meeting_depth
#print axioms shortcut_digit_split
#print axioms firstImageArrival_iff
#print axioms arrival_progression
#print axioms arrivalClock_linear
#print axioms firstImageArrival_one
#print axioms firstImageArrival_forty
#print axioms mersenneArrival_iff
#print axioms mersenne_twenty
#print axioms runArrival_iff
#print axioms RunClock.mersenne
#print axioms runArrival_thirtySix_first
#print axioms runArrival_thirtySix
#print axioms runArrival_forty
#print axioms orbit_reciprocal_tail
#print axioms injectiveOrbit_iff_escape
#print axioms injectiveOrbit_iff_adjusted
#print axioms noEscape_iff_correctionTest
#print axioms noEscape_iff_runFloor
#print axioms NoEscape.run_delay
#print axioms run_delay_twentyTwo
#print axioms RunTail.width
#print axioms RunCut.spacing
#print axioms earlyRun_count
#print axioms earlyRun_zero_density

open ConjectureLab.Collatz.Bernstein

/-- The real target -5 can be prescribed after any finite prefix of
the example of value -3/2. It cannot be prescribed after all at once. -/
example :
    (∀ k : ℕ, ∃ w : Word, Aperiodic w ∧ HasValue w (-5) ∧ ∀ i < k, w i = dyadic 3 i) ∧
      ¬∃ w : Word, HasValue w (-5) ∧ ∀ k : ℕ, ∀ i < k, w i = dyadic 3 i :=
  change_real_limit even_denominator.1 even_denominator.2.1 (by norm_num)

/-- Both words give -5 in the reals. They disagree even modulo 2. -/
example :
    HasValue mismatch (-5) ∧ HasValue repeated (-5) ∧
      Residue mismatch 1 0 1 ∧ Residue repeated 1 1 1 :=
  ⟨mismatch_example.2.1, repeated_example.2.1, by unfold Residue; decide +kernel,
    by unfold Residue; decide +kernel⟩

#print axioms value_eq_sum
#print axioms stable_residues
#print axioms compatible_residues
#print axioms represents_iff
#print axioms Represents.converges_iff
#print axioms noEscape_iff_no_integral_limit
#print axioms noEscape_iff_offset
#print axioms Seed.density
#print axioms Seed.error_bound
#print axioms even_denominator
#print axioms mismatch_example
#print axioms repeated_example
#print axioms Aperiodic.eventually_distinct
#print axioms Aperiodic.infinite_range
#print axioms NegativeTrace.sparse
#print axioms Aperiodic.no_lattice
#print axioms commonValue_iff_periodic
#print axioms Aperiodic.eventually_not_oddDen
#print axioms aperiodic_range
#print axioms aperiodic_prefix_iff
#print axioms residue_iff_prefix
#print axioms itinerary_aperiodic
#print axioms attainable_iff
#print axioms all_residues_iff
#print axioms all_precisions_iff
#print axioms finite_but_not_joint
#print axioms change_real_limit
#print axioms noEscape_iff_finite_exclusion

open ConjectureLab.Collatz.Dual

/-- An explicit solution with two nonzero entries. -/
example : Source 1 (green 1 0 2) ∧ green 1 0 2 1 = 16 / 7 ∧ green 1 0 2 2 = 36 / 7 := by
  refine ⟨residual_green (by decide) (by decide) (by decide +kernel), ?_, ?_⟩ <;>
    norm_num [green, visits, Finset.sum_range_succ, atom, slopeSq, oddSteps, orbit, shortcut]

/-- 3, 5, 8, 4, 2, 1. The first two steps use odd inputs. -/
example : ∃ b, Admissible b ∧ Source 3 b ∧ b 1 = 81 / 448 := by
  have eq : Source 3 (green 3 5 2) :=
    residual_green (by decide) (by decide) (by decide +kernel)
  obtain ⟨_, fin⟩ := green_finite 3 5 2
  obtain ⟨_, bound⟩ := finite_bounded fin
  have h := bounded_admissible bound
  refine ⟨_, h, eq, ?_⟩
  have first : ∀ j < 5, orbit shortcut j 3 ≠ 1 := by decide +kernel
  rw [eq.at_one h (by decide) first (by decide +kernel)]
  norm_num [slopeSq, oddSteps, shortcut]

#print axioms Balance.zero_of_repeat
#print axioms survival_balance
#print axioms survival_positive_iff
#print axioms survival_greatest
#print axioms noEscape_iff_balance
#print axioms escape_iff_probability
#print axioms BalancedProbability.proportions
#print axioms pairing
#print axioms annihilated
#print axioms weighted_zero
#print axioms weight_total
#print axioms maximum_principle
#print axioms periodic_zero
#print axioms progression_small
#print axioms residual_visits
#print axioms residual_green
#print axioms green_finite
#print axioms Admissible.unique
#print axioms repeats_iff_finite_source
#print axioms repeats_iff_test
#print axioms Source.support
#print axioms Source.at_one
#print axioms collatz_iff_source
