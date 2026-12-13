module

public import ConjectureLab.CollatzPrimitiveReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The largest slope at each inverse odd depth

For a fixed target prime to three, every depth occurs. Increasing the
required number of odd steps strictly increases the least time.
Concatenation transports all the slopes at once.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- Multiplicative coefficient of a shortcut word. -/
def gain (t d : ℕ) : ℝ := 3^d / 2^t

/-- We use this expression only at targets prime to three. -/
def best (y d : ℕ) : ℝ := gain (cost d y) d

theorem gain_pos (t d : ℕ) : 0 < gain t d := by unfold gain; positivity

theorem best_pos (y d : ℕ) : 0 < best y d := gain_pos _ _

theorem gain_add (t d r b : ℕ) :
    gain (t+r) (d+b) = gain t d * gain r b := by
  simp only [gain,pow_add]
  ring

theorem gain_le (h : Path t d x y) : gain t d ≤ best y d := by
  unfold gain best
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (cost_le h))

theorem gain_bound (h : Path t d x y) : gain t d * x ≤ (y : ℝ) := by
  have le := (shortcut_envelope t x).1
  rw [h.1,h.2] at le
  rw [gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (y : ℝ)]
  exact_mod_cast le

theorem cost_zero (y : ℕ) : cost 0 y = 0 :=
  Nat.eq_zero_of_le_zero (cost_le (show Path 0 0 y y from ⟨rfl,rfl⟩))

@[simp] theorem best_zero (y : ℕ) : best y 0 = 1 := by
  simp [best,cost_zero,gain]

theorem trim (h : Path t (d+1) x y) : ∃ r < t, ∃ z, Path r d z y := by
  induction t generalizing x with
  | zero => have := h.2; simp [oddSteps] at this
  | succ t ih =>
    have endpt : orbit shortcut t (shortcut x) = y := h.1
    have count := h.2
    rw [oddSteps] at count
    split at count
    · obtain ⟨r,l,z,q⟩ := ih ⟨endpt,by omega⟩
      exact ⟨r,by omega,z,q⟩
    · exact ⟨t,by omega,shortcut x,endpt,by omega⟩

theorem cost_strict (unit : ¬3 ∣ y) : StrictMono (fun d => cost d y) := by
  apply strictMono_nat_of_lt_succ
  intro d
  obtain ⟨_,h⟩ := cost_spec (d+1) unit
  obtain ⟨_,l,_,q⟩ := trim h
  exact (cost_le q).trans_lt l

theorem transport (unit : ¬3 ∣ x) (h : Path t b x y) (d : ℕ) :
    best x d * gain t b ≤ best y (d+b) := by
  obtain ⟨_,q⟩ := cost_spec d unit
  simpa only [gain_add,best] using gain_le (q.join h)

theorem gain_balance (h : Path t b x y) :
    gain t b * survival y = survival x := by
  have a := survival_balance.iterate x t
  rw [h.1,h.2,pow_one,pow_one] at a
  rw [gain,div_mul_eq_mul_div,← a,mul_div_cancel_left₀ _ (by positivity)]

end
end InverseMass
end ConjectureLab.Collatz
