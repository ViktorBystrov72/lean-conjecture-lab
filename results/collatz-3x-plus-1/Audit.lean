import ConjectureLab.CollatzEscape
import ConjectureLab.CollatzRunSparsity

/-! Kernel-reduced instances of the sharp clocks and an axiom audit. -/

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
