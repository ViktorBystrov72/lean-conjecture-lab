module

public import ConjectureLab.CollatzReturnDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A narrow range for the endpoint correction

A rational power certificate puts the position-adjusted angle
between -9.1 and 1.1. Thus the timing uncertainty for an entire
string comes from two endpoints and one nonnegative drift.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def delay (x : ℕ) := 27*phaseAt x - position x

def meanTime := 19+27*angle

variable {x n : ℕ}

set_option maxHeartbeats 8000000 in
theorem power_bounds : ∀ c ∈ words,
    radix^(10*place c) ≤ radix^91*(start c)^270 ∧
    (stop c)^270 ≤ radix^(11+10*place c) := by decide +kernel

theorem coordinate_bounds (h : Visit x) :
    radix^(10*position x) ≤ radix^91*(location x)^270 ∧
    (location x)^270 ≤ radix^(11+10*position x) := by
  obtain ⟨a,m⟩ := h
  let c := x/3^a
  obtain ⟨l,r⟩ := head_bounds.mp (show x/3^a=c from rfl)
  have q : UnitAt ((x:ℚ)/3^a) c := by
    unfold UnitAt
    rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),mul_comm,mul_comm _ ((3:ℚ)^a)]
    exact ⟨l,r⟩
  obtain ⟨p,b⟩ := piece m q
  rw [position,symbol_eq m rfl,at_head m rfl]
  obtain ⟨lo,hi⟩ := power_bounds c m
  have nz := zero_le_one.trans (tiles _ m).2.2.2.1
  have pr := radix_pos
  exact ⟨lo.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nz p _) (by positivity)),
    (pow_le_pow_left₀ (nz.trans p) b.le _).trans hi⟩

theorem delay_bounds (h : Visit x) : -91/10 ≤ delay x ∧ delay x ≤ 11/10 := by
  have pr : (0:ℝ) < radix := by exact_mod_cast radix_pos
  have pl : (0:ℝ) < location x := by exact_mod_cast zero_lt_one.trans_le (location_band h).1
  have l : (radix:ℝ)^(10*position x) ≤ (radix:ℝ)^91*(location x:ℝ)^270 := by
    exact_mod_cast (coordinate_bounds h).1
  have r : (location x:ℝ)^270 ≤ (radix:ℝ)^(11+10*position x) := by
    exact_mod_cast (coordinate_bounds h).2
  have a := Real.log_le_log (by positivity) l
  have b := Real.log_le_log (by positivity) r
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at a
  rw [Real.log_pow,Real.log_pow] at b
  push_cast at a b
  have w := width_pos
  unfold delay phaseAt
  constructor <;> field_simp <;> unfold width <;> linarith only [a,b]

theorem mean_identity : meanTime * width = Real.log 3 := by
  rw [meanTime,angle,add_mul,mul_assoc,div_mul_cancel₀ _ width_pos.ne',width,radix,stride]
  push_cast
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_ofNat]
  ring

theorem Marked.timeline (m : Marked x) (n : ℕ) :
    (ticks n x:ℝ) = n*meanTime + delay x - delay (state n x) + 27*driftAt (ticks n x) x := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (m.elapsed n)
  push_cast at e
  unfold delay meanTime
  linarith only [e,m.equation n]


end
end ReturnRotation
end ConjectureLab.Collatz
