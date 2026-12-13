module

public import ConjectureLab.CollatzSeparationApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Examples at binary lengths 27 and 65

The known return has disjoint ternary cylinders despite missing the
factor of two. Length 65 satisfies the stronger condition.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p u : ℕ}

def sharpCheck (p u : ℕ) : Bool :=
  recordCheck p u && decide (∀ q < p, ∀ v < q, 3^v < 2^q →
    2^(p+p)*3^v < 2^q*3^(u+u))

theorem sharp_iff : Sharp p u ↔ sharpCheck p u = true := by
  rw [sharpCheck,Bool.and_eq_true,← record_iff,decide_eq_true_eq]
  exact ⟨fun s => ⟨s.toRecord,fun q lt v _ => s.margin q lt v⟩,
    fun h => ⟨h.1,fun q lt v lo => h.2 q lt v (binary_longer lo) lo⟩⟩

theorem not_sharp_27 : ¬ Sharp 27 17 := by
  intro s
  exact (by decide : ¬ 2^(27+27)*3^5 < 2^8*3^(17+17)) (s.margin 8 (by decide) 5 (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sharp_65 : Sharp 65 41 := sharp_iff.mpr (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem clean_27 : Clean 27 47 24 := (clean_check (by decide)).mp (by decide +kernel)

theorem free_27 : Free (track 47 24) 27 := (clean_iff record_27 return_27).mp clean_27

theorem fresh_27 : Fresh 27 47 := (fresh_iff record_27 return_27).mpr free_27

theorem base_27 : Base (track 47 24) 27 17 := return_base return_27 record_27 fresh_27

theorem period_two : Base (fun i => orbit shortcut i 1) 2 1 :=
  cycle_base (by decide) (record_iff.mpr (by decide +kernel)) (by decide)

end
end Separation
end ConjectureLab.Collatz
