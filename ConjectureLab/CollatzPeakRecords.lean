module

public import ConjectureLab.CollatzPeakSelection
public import ConjectureLab.CollatzRecordStepPrevious
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The next one-sided record

The next record exists above every record, including the first.
A difference of two logarithmic gaps in the record interval has
very few possibilities if the elapsed times are close.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

open Markers (Record)
open RecordSteps (Neighbor)

theorem record_small (a : Record p u) : gap p u < Real.log 3 := by
  have l := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)
  rcases le_or_gt p 1 with h | h
  · have t : (p:ℝ) ≤ 1 := by exact_mod_cast h
    have k := mul_le_mul_of_nonneg_right t (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have m := mul_nonneg (Nat.cast_nonneg (α := ℝ) u)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    unfold gap
    linarith only [l,k,m]
  have b := RecordSteps.best a h (v := 0) (RecordSteps.positive.mpr (by decide))
  simpa [gap] using b.trans (show gap 1 0 < Real.log 3 by simpa [gap] using l)

theorem order_odd (a : i ≤ j) (h : gap j b - gap i d < Real.log 3) : d ≤ b := by
  by_contra! e
  have l := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast a)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have g := mul_le_mul_of_nonneg_right (show (b:ℝ)+1 ≤ d by exact_mod_cast e)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  unfold gap at h
  linarith only [l,g,h]

theorem record_unique (a : Record p u) (b : Record p v) : u = v := by
  have A := RecordSteps.good a
  have B := RecordSteps.good b
  exact le_antisymm (order_odd le_rfl (by linarith only [A,record_small b] :
    gap p v - gap p u < Real.log 3))
    (order_odd le_rfl (by linarith only [B,record_small a] :
    gap p u - gap p v < Real.log 3))

theorem next_record (a : Record p u) : ∃ q v, Neighbor q v p u := by
  classical
  have e : ∃ q, p < q ∧ ∃ v, Record q v := by
    obtain ⟨q,v,b,h⟩ := Markers.record_near (3^p)
    exact ⟨q,(h.deep le_rfl).trans (Markers.binary_longer b.gap),v,b⟩
  obtain ⟨lt,v,b⟩ := Nat.find_spec e
  have lp := Markers.binary_longer a.gap
  obtain ⟨r,w,c⟩ := RecordSteps.neighbor b (by omega)
  have h := c.no_middle lt a
  have l : r ≤ p := le_of_not_gt fun j =>
    Nat.find_min e c.short ⟨j,w,c.previous⟩
  obtain rfl := h.antisymm l
  obtain rfl := record_unique a c.previous
  exact ⟨_,_,c⟩

theorem short_difference (h : Neighbor q v p u) (a : i ≤ j) (b : j < i+q)
    (pos : 0 < gap j f - gap i d) (hi : gap j f - gap i d ≤ gap p u) :
    gap j f - gap i d = gap p u ∧ j = i+p ∧ f = d+u := by
  have le := order_odd a (hi.trans_lt (record_small h.previous))
  have e := RecordSteps.gap_sub a le
  have z := h.shortest (show j-i < q by omega) (w := f-d) (e.symm ▸ pos)
  rw [e] at z
  have eq := hi.antisymm z
  have wt : j-i = p := by
    rcases lt_trichotomy (j-i) p with l | m | l
    · exact (RecordSteps.gap_ne l _ _ (e.trans eq)).elim
    · exact m
    exact (RecordSteps.gap_ne l _ _ (e.trans eq).symm).elim
  have m := e.trans eq
  rw [wt,gap,gap] at m
  have o : ((f-d:ℕ):ℝ)*Real.log 3 = u*Real.log 3 := by linarith only [m]
  have r : f-d = u := by
    exact_mod_cast mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ)<3)).ne' o
  exact ⟨eq,by omega,by omega⟩

end
end Peaks
end ConjectureLab.Collatz
