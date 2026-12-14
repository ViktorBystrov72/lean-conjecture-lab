module

public import ConjectureLab.CollatzLeftWords
public import ConjectureLab.CollatzTransitionPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Calibrating the two counts on the nine visit cells

At a visit the signed combination 19P - 27Q of the two potentials
is the reference index plus a single global constant. The finite
certificate uses a common offset eight, independently of the input
and of the offset in the definition of the potential.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

open Transitions

theorem rank_interval {c : ℕ} (pz : 0 < z) (head : x/3^a=c)
    (lo : 3^k*z ≤ 3^8*c) (hi : 3^8*(c+1) ≤ 3^(k+1)*z) :
    rankAt (H+8) x z = H+a+(k+1) := by
  obtain ⟨l,r⟩ := prefix_iff.mp head
  apply le_antisymm
  · rw [rank_le pz]
    calc
      _ ≤ 3^(H+8)*(3^a*(c+1)) := Nat.mul_le_mul_left _ r
      _ = 3^(H+a)*(3^8*(c+1)) := by rw [pow_add,pow_add]; ring
      _ ≤ 3^(H+a)*(3^(k+1)*z) := Nat.mul_le_mul_left _ hi
      _ = _ := by rw [pow_add _ (H+a),mul_assoc]
  · rw [← add_assoc,← Nat.lt_iff_add_one_le,← not_le,rank_le pz,not_le]
    calc
      _ = 3^(H+a)*(3^k*z) := by rw [pow_add _ (H+a),mul_assoc]
      _ ≤ 3^(H+a)*(3^8*c) := Nat.mul_le_mul_left _ lo
      _ = 3^(H+8)*(3^a*c) := by rw [pow_add,pow_add]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le l) (by positivity)

/-- Candidate last excluded exponent at offset eight. -/
def trial (c z : ℕ) : ℕ :=
  ((List.range 13).reverse.find? (fun k => decide (3^k*z ≤ 3^8*c))).getD 0

def testRow (i : Slot) (j : ℕ) := trial (word i) (cell j)

def rowSum (i : Slot) := ∑ j ∈ range 19, (testRow i j + 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem calibration_table : ∀ i : Slot,
    (∀ j : Fin 19, 3^testRow i j*cell j ≤ 3^8*word i ∧
      3^8*(word i+1) ≤ 3^(testRow i j+1)*cell j) ∧
    19*(phase i+1)+3356 = 27*rowSum i+index i := by decide +kernel

def shift := offset cell 19 - 8

theorem shift_eq : offset cell 19 = shift+8 := by
  have le : cell 0 ≤ offset cell 19 := le_sup (f := cell) (mem_range.mpr (by decide : 0<19))
  exact (Nat.sub_add_cancel (le_trans (by decide : 8 ≤ cell 0) le)).symm

theorem left_value {i : Slot} (m : Mark x i a) :
    leftHeight x = 19*(shift+a)+rowSum i := by
  have e (j : ℕ) (hj : j ∈ range 19) :
      rankAt (offset cell 19) x (cell j) = shift+a+(testRow i j+1) := by
    obtain ⟨l,r⟩ := (calibration_table i).1 ⟨j,mem_range.mp hj⟩
    rw [shift_eq]
    exact rank_interval (cycle19.positive region3 j) m l r
  have all := sum_congr rfl e
  rw [sum_add_distrib,sum_const,card_range] at all
  exact all

theorem calibration {i : Slot} (m : Mark x i a) (hi : 297 ≤ x) :
    19*rightHeight x + 3356 + 27*19*shift =
      27*leftHeight x + index i + 19*rightHeight (Tally.ref 0) := by
  rw [left_value m,rightHeight,rightHeight,m.value hi]
  have := (calibration_table i).2
  omega

end
end CutPairs
end ConjectureLab.Collatz
