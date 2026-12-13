module

public import ConjectureLab.CollatzWheelIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reading the nine symbols from cumulative counts

Use the nine right endpoints of the joined intervals. The
last one is the right endpoint of the whole circle. The tests
at these nine cuts distinguish all visits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X Y T U : ℕ → ℕ} {p u n w x y i : ℕ} {j k : Slot} {a b : ℕ}

def edge (i : Slot) := Real.log (stop (word i):ℝ) / width

def boundary (X T : ℕ → ℕ) (n : ℕ) (i : Slot) := cut X T n (edge i)

theorem endpoint (i : Slot) : 0 ≤ edge i ∧ edge i ≤ 1 := by
  obtain ⟨_,_,_,l,m,r,_⟩ := tiles _ (List.get_mem words i)
  have a : (1:ℝ) < stop (word i) := by exact_mod_cast l.trans_lt m
  have h : (stop (word i):ℝ) ≤ radix := by exact_mod_cast r
  exact ⟨(div_pos (Real.log_pos a) width_pos).le,
    (div_le_one width_pos).mpr (Real.log_le_log (zero_lt_one.trans a) h)⟩

theorem terminal : edge 8=1 := by
  have e : stop (word 8)=radix := by decide +kernel
  rw [edge,e]
  exact div_self width_pos.ne'

theorem order_table : ∀ i j : Slot, i<j → stop (word i) ≤ start (word j) := by decide +kernel

theorem point_cut (m : Mark x j a) : theta x ≤ edge j := by
  have e := ends m
  have p : 1 ≤ (start (word j):ℝ) := by
    exact_mod_cast (tiles _ (List.get_mem words j)).2.2.2.1
  exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans (p.trans_lt e.1)) e.2)
    width_pos.le

theorem before_cut (m : Mark x k a) (lt : j < k) : edge j < theta x := by
  obtain ⟨_,_,_,l,t,_⟩ := tiles _ (List.get_mem words j)
  have a : (0:ℝ)<stop (word j) := by exact_mod_cast zero_lt_one.trans (l.trans_lt t)
  have u : (stop (word j):ℝ) < right x :=
    lt_of_le_of_lt (by exact_mod_cast order_table j k lt) (ends m).1
  exact div_lt_div_of_pos_right (Real.log_lt_log a u) width_pos

theorem Listing.final_cut (l : Listing X p u n w T) : boundary X T n 8=n := by
  have e : cutSet X T n 1=range n := by
    ext i
    rw [include_cut,mem_range]
    exact ⟨And.left,fun lt => ⟨lt,(bounds (l.spec i lt.le).2.1).2⟩⟩
  rw [boundary,terminal,cut,e,card_range]

end
end RecordWheel
end ConjectureLab.Collatz
