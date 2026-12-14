module

public import ConjectureLab.CollatzResidueTreeTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Four additional integer bounds for mean potentials
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Partners Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 120000000 in
theorem more_upper :
    upper 14 2 1 ≤ 102080*2^14 ∧ upper 15 2 1 ≤ 96100*2^15 ∧
    upper 16 2 1 ≤ 90400*2^16 ∧ upper 18 2 1 ≤ 80420*2^18 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem mean_bounds :
    mean 14 potential ≤ 10208/10000 ∧ mean 15 potential ≤ 961/1000 ∧
    mean 16 potential ≤ 904/1000 ∧ mean 18 potential ≤ 8042/10000 := by
  obtain ⟨a,b,c,d⟩ := more_upper
  exact ⟨by convert mean_upper a using 1; norm_num,by convert mean_upper b using 1; norm_num,
    by convert mean_upper c using 1; norm_num,by convert mean_upper d using 1; norm_num⟩

end
end Joint
end ConjectureLab.Collatz
