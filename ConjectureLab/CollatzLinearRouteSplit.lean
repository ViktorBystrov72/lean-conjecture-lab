module

public import ConjectureLab.CollatzLinearRoutePay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting a finite average by the first packet from below
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem distribute (l : readout j+j ≤ k) (a : ℝ) :
    a = ∑ h ∈ range (k+1), ∑ i ∈ lengths k h, if j=i then a else 0 := by
  rw [sum_eq_single_of_mem (readout j) (mem_range.mpr (by omega)),sum_ite_eq]
  · rw [ite_eq_left (mem_lengths.mpr ⟨rfl,by omega⟩)]
  intro h _ ne
  apply sum_eq_zero
  intro i hi
  have e := (mem_lengths.mp hi).1
  exact ite_eq_right (by rintro rfl; exact ne e.symm)

def part (r t j : ℕ) (F : ℕ → ℝ) (w : List Bool) (y : ℕ) :=
  if trail (digits t y w)=j then pay r t F w y else 0

theorem divide (s : Slice b m r t k) (p : 0 < r) (F : ℕ → ℝ) :
    (𝔼 w ∈ flips k, ∑ y ∈ active b t, pay r t F w y) =
      ∑ h ∈ range (k+1), ∑ j ∈ lengths k h,
        𝔼 w ∈ flips k, ∑ y ∈ active b t, part r t j F w y := by
  simp only [← expect_sum_comm (flips k) (lengths k _)]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro w hw
  simp only [sum_comm (s:=lengths k _) (t:=active b t)]
  rw [sum_comm (s:=range _) (t:=active b t)]
  apply sum_congr rfl
  intro y hy
  have l := mem_flips.mp hw
  have d := fits_lower (w:=w) (by rw [l]; exact s) hy p
  rw [l] at d
  exact distribute d _

theorem separate (p : 0 < r) (hj : j ∈ lengths k h) (a : n+k=t) (F : ℕ → ℝ) :
    (𝔼 u ∈ flips k, ∑ y ∈ active b t, part r t j F u y) =
      𝔼 v ∈ flips (h+j), 𝔼 w ∈ flips (k-(h+j)), ∑ y ∈ active b t,
        pay (r-(h+j)) t (packet (n+j+h) j h F v) w y := by
  obtain ⟨c,d⟩ := mem_lengths.mp hj
  conv_lhs => rw [← Nat.sub_add_cancel (by omega : h+j ≤ k),average_append,expect_comm]
  apply expect_congr rfl
  intro v hv
  apply expect_congr rfl
  intro w hw
  have := mem_flips.mp hw
  exact sum_congr rfl fun y _ => pay_split p c (by omega) (mem_flips.mp hv) F y

end
end ConjectureLab.Collatz.LinearRoute
