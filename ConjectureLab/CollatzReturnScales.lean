module

public import ConjectureLab.CollatzItineraryExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Joining the nine intervals in reference order

The nine normalized unit intervals tile one multiplicative
interval. Each of the eighteen rows applies the same multiplier,
with a single wrap on four of the rows.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def radix : ℚ := 2^27 / 3^17

def stride : ℚ := 3^12 / 2^19

def place : ℕ → ℕ
  | 243 => 4
  | 183 => 6
  | 207 => 9
  | 351 => 13
  | 891 => 18
  | 669 => 20
  | 335 => 21
  | 189 => 25
  | 95 => 26
  | _ => 0

def factor : ℕ → ℚ
  | 243 => 1/243
  | 183 => 4/729
  | 207 => 32/6561
  | 351 => 512/177147
  | 891 => 16384/14348907
  | 669 => 65536/43046721
  | 335 => 131072/43046721
  | 189 => 2097152/387420489
  | 95 => 4194304/387420489
  | _ => 0

def start (c : ℕ) := factor c*c
def stop (c : ℕ) := factor c*((c:ℚ)+1)

def carry (c d : ℕ) : ℕ := if c=95 ∨ c=189 ∧ d=243 then 1 else 0

theorem factors : 1 < stride ∧ stride < radix := by decide +kernel

theorem radix_one : 1 < radix := factors.1.trans factors.2
theorem radix_pos : 0 < radix := zero_lt_one.trans radix_one
theorem stride_pos : 0 < stride := zero_lt_one.trans factors.1

theorem tiles : ∀ c ∈ words, 0 < factor c ∧ 4 ≤ place c ∧ place c ≤ 26 ∧
    1 ≤ start c ∧ start c < stop c ∧ stop c ≤ radix ∧
    (stop c = radix ∨ ∃ d ∈ words, stop c = start d) := by decide +kernel

theorem disjoint : ∀ c ∈ words, ∀ d ∈ words,
    start c ≤ start d → start d < stop c → c=d := by decide +kernel

theorem initial : 243 ∈ words ∧ start 243 = 1 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem rows : ∀ e ∈ entries,
    place e.1 + e.2.2.1 = 19 + 27*carry e.1 e.2.1 + place e.2.1 ∧
    radix^carry e.1 e.2.1 * factor e.2.1 * Itinerary.scale e = stride * factor e.1 := by
  decide +kernel

theorem carry_le (c d : ℕ) : carry c d ≤ 1 := by unfold carry; split <;> decide


end
end ReturnRotation
end ConjectureLab.Collatz
