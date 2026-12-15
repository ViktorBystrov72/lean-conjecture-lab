module

public import ConjectureLab.CollatzHistoryUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested intervals for the score along a backward history
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- Every vertex can have arbitrarily deep odd ancestry. This rules out
stopping at a multiple of three and taking only doublings from then on. -/
structure History (z : ℕ) (w : ℕ → ℕ) : Prop where
  start : w 0 = z
  step : ∀ i, shortcut (w (i+1)) = w i
  unit : ∀ i, ¬3 ∣ w i

variable {w : ℕ → ℕ}

def count (w : ℕ → ℕ) (i : ℕ) := oddSteps i (w i)
def slope (w : ℕ → ℕ) (i : ℕ) := gain i (count w i)
def credit (w : ℕ → ℕ) (i : ℕ) := score (count w i) i (w i) (w 0)
def width (w : ℕ → ℕ) (i : ℕ) := slope w i * ceiling (w i)
def cap (w : ℕ → ℕ) (i : ℕ) := credit w i + width w i

theorem History.path (h : History z w) (i : ℕ) : Path i (count w i) (w i) z := by
  refine ⟨?_,rfl⟩
  induction i with
  | zero => exact h.start
  | succ i ih => rw [orbit,h.step,ih]

theorem History.target (h : History z w) : ¬3 ∣ z := h.start ▸ h.unit 0

theorem History.count_succ (h : History z w) (i : ℕ) :
    count w (i+1) = oddSteps 1 (w (i+1)) + count w i := by
  rw [count,show oddSteps (i+1) (w (i+1)) = oddSteps (1+i) (w (i+1)) by rw [add_comm i],
    oddSteps_add]
  change _ + oddSteps i (shortcut (w (i+1))) = _
  rw [h.step,count]

theorem History.slope_succ (h : History z w) (i : ℕ) :
    slope w (i+1) = gain 1 (oddSteps 1 (w (i+1))) * slope w i := by
  rw [slope,h.count_succ,slope,← gain_add,add_comm 1 i]

theorem History.credit_succ (h : History z w) (i : ℕ) :
    credit w (i+1) = credit w i +
      slope w i * score (oddSteps 1 (w (i+1))) 1 (w (i+1)) (w i) := by
  rw [credit,credit,slope,h.count_succ]
  simpa only [Nat.one_add] using
    score_concat (oddSteps 1 (w (i+1))) 1 (w (i+1)) (w i) i (count w i) (w 0)

theorem History.cap_succ (h : History z w) (i : ℕ) :
    cap w (i+1) = credit w i + slope w i * via (w (i+1)) := by
  rw [cap,width,h.credit_succ,h.slope_succ,via_eq,h.step]
  ring

theorem History.increasing (h : History z w) : Monotone (credit w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [h.credit_succ,score_gain]
  exact le_add_of_nonneg_right (mul_nonneg (gain_pos _ _).le
    (sub_nonneg.mpr (gain_bound
      (show Path 1 (oddSteps 1 (w (i+1))) (w (i+1)) (w i) from ⟨h.step i,rfl⟩))))

theorem History.decreasing (h : History z w) : Antitone (cap w) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [h.cap_succ,cap,width]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (via_le (h.unit _) (h.step i)) (gain_pos _ _).le)

end
end ConjectureLab.Collatz.Histories
