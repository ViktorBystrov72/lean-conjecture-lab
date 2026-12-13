module

public import ConjectureLab.CollatzMixedLast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Contraction of the mean squared difference

The even parent preserves a ternary period. Valid odd parents
map injectively into the preceding period. Summing the local
comparison shows contraction under simultaneous depth shifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem gap_reads (h : i ≤ j) : Reads j (gap i j) := by
  intro x y u v e
  rw [gap,gap,same_depth h u v e,same_depth le_rfl u v e]

theorem even_total (h : i ≤ j) (pj : 0 < j) :
    ∑ y ∈ units j, gap i j (2*y) ≤ ∑ y ∈ units j, gap i j y := by
  apply sum_le_sum_of_injOn (fun y => (2*y)%3^j)
  · intro x a y b e
    have c := Routing.pow32 j 1
    rw [pow_one] at c
    exact (Nat.ModEq.cancel_left_of_coprime c (show 2*x ≡ 2*y [MOD 3^j] from e)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp a).1) (mem_range.mp (mem_filter.mp b).1)
  · apply image_subset_iff.mpr
    intro x a
    have u := (mem_filter.mp a).2
    exact reduce_unit pj (by omega)
  · intro y a
    have u := (mem_filter.mp a).2
    have v : ¬3 ∣ 2*y := by omega
    exact le_of_eq (gap_reads h _ _ v (mem_filter.mp (reduce_unit pj v)).2
      (Nat.mod_modEq _ _).symm)
  · exact fun _ _ _ => gap_nonneg _ _ _

theorem prior_inj (x y : ℕ) (lx : x < 3^(j+1)) (ly : y < 3^(j+1))
    (u : valid x) (v : valid y) (e : prior x % 3^j = prior y % 3^j) : x = y := by
  have a : prior x ≡ prior y [MOD 3^j] := e
  have b := (a.mul_left' 3).add_right 1
  rw [u.1,v.1,← pow_succ'] at b
  have c := Routing.pow32 (j+1) 1
  rw [pow_one] at c
  exact (Nat.ModEq.cancel_left_of_coprime c b).eq_of_lt_of_lt lx ly

theorem odd_total (h : i ≤ j) (pj : 0 < j) :
    ∑ y ∈ units (j+1), oddGap i j y ≤ ∑ z ∈ units j, gap i j z := by
  classical
  unfold oddGap
  rw [← sum_filter]
  apply sum_le_sum_of_injOn (fun y => prior y%3^j)
  · intro x a y b e
    exact prior_inj x y (mem_range.mp (mem_filter.mp (mem_filter.mp a).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp b).1).1) (mem_filter.mp a).2
      (mem_filter.mp b).2 e
  · exact image_subset_iff.mpr fun _ a => reduce_unit pj (mem_filter.mp a).2.2
  · intro y a
    have v := (mem_filter.mp a).2.2
    exact le_of_eq (gap_reads h _ _ v (mem_filter.mp (reduce_unit pj v)).2
      (Nat.mod_modEq _ _).symm)
  · exact fun _ _ _ => gap_nonneg _ _ _

def distance (i j : ℕ) := expect j (gap i j)

theorem distance_nonneg (i j : ℕ) : 0 ≤ distance i j :=
  expect_nonneg j (gap_nonneg _ _)

theorem contract (pi : 0 < i) (h : i ≤ j) :
    distance (i+1) (j+1) ≤ distance i j := by
  have pj := pi.trans_le h
  have a := sum_le_sum (s := units (j+1)) fun y h =>
    local_bound pi pj (mem_filter.mp h).2
  rw [sum_add_distrib,← mul_sum,← mul_sum] at a
  have b := even_total (Nat.succ_le_succ h) (Nat.succ_pos j)
  have c := odd_total h pj
  rw [distance,distance,expect,expect,pow_succ,← div_div]
  rw [div_right_comm,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [a,b,c]

end
end MixedSlopes
end ConjectureLab.Collatz
