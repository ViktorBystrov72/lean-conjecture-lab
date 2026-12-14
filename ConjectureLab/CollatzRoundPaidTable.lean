module

public import ConjectureLab.CollatzRoundPaid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five partial sums of the expected charges
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 180000000 in
theorem floor_check :
    20954*6^15 ≤ 10000*paid 15 2 1 ∧ 21436*6^16 ≤ 10000*paid 16 2 1 ∧
    21864*6^17 ≤ 10000*paid 17 2 1 ∧ 22275*6^18 ≤ 10000*paid 18 2 1 ∧
    22654*6^19 ≤ 10000*paid 19 2 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem prefix_bounds :
    20954/10000 ≤ budget 15 2 ∧ 21436/10000 ≤ budget 16 2 ∧
    21864/10000 ≤ budget 17 2 ∧ 22275/10000 ≤ budget 18 2 ∧
    22654/10000 ≤ budget 19 2 := by
  obtain ⟨a,b,c,d,e⟩ := floor_check
  exact ⟨by simpa using budget_lower a,by simpa using budget_lower b,
    by simpa using budget_lower c,by simpa using budget_lower d,by simpa using budget_lower e⟩

end
end ConjectureLab.Collatz.Rounding
