module

public import ConjectureLab.CollatzHistoryIntervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One limit of the two endpoints at every unit target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {w : ℕ → ℕ}

def value (w : ℕ → ℕ) : ℝ := ⨆ i, credit w i

theorem credit_zero (w : ℕ → ℕ) : credit w 0 = 0 := by
  simp [credit,count,oddSteps,score]

theorem History.cap_zero (h : History z w) : cap w 0 = ceiling z := by
  simp [cap,credit_zero,width,slope,gain,count,oddSteps,h.start]

theorem History.strict (h : History z w) (i : ℕ) : credit w i < ceiling z := by
  rw [credit,h.start]
  exact strict_unit (h.unit _) (h.path _)

theorem History.bounded (h : History z w) : BddAbove (Set.range (credit w)) := by
  exact ⟨ceiling z,by rintro _ ⟨i,rfl⟩; exact (h.strict i).le⟩

theorem History.credit_limit (h : History z w) :
    Tendsto (credit w) atTop (nhds (value w)) :=
  tendsto_atTop_ciSup h.increasing h.bounded

theorem History.width_limit (h : History z w) :
    Tendsto (width w) atTop (nhds 0) := by
  apply tendsto_order.mpr
  refine ⟨fun c l => Eventually.of_forall fun i => l.trans_le
    (mul_nonneg (gain_pos _ _).le (ceiling_bounds (h.unit i)).1),?_⟩
  exact fun _ l => (uniform_width h.target l).mono fun i f => f _ _ (h.unit i) (h.path i)

theorem History.cap_limit (h : History z w) :
    Tendsto (cap w) atTop (nhds (value w)) := by
  have r := h.credit_limit.add h.width_limit
  rw [add_zero] at r
  exact r

theorem History.bracket (h : History z w) (i : ℕ) :
    credit w i ≤ value w ∧ value w ≤ cap w i :=
  ⟨le_ciSup h.bounded i,le_of_tendsto h.cap_limit
    ((eventually_ge_atTop i).mono fun _ l => h.decreasing l)⟩

theorem History.bounds (h : History z w) : 0 ≤ value w ∧ value w ≤ ceiling z := by
  simpa only [credit_zero,h.cap_zero] using h.bracket 0

theorem History.cap_eq (h : History z w) :
    value w = ceiling z ↔ ∀ i, cap w i = ceiling z := by
  refine ⟨fun f i => le_antisymm ((h.decreasing (Nat.zero_le i)).trans_eq h.cap_zero)
    (f ▸ (h.bracket i).2),fun f => ?_⟩
  exact tendsto_nhds_unique h.cap_limit (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (f i).symm))

end
end ConjectureLab.Collatz.Histories
