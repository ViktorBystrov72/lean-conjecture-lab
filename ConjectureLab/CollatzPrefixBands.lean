module

public import ConjectureLab.CollatzPrefixTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPhaseRange

/-!
# Common clocks in a narrow band

Changing the proportion of odd steps between two laps forces a
directed crossing. Thus all laps whose odd states fit in one band
of ratio at most nine have the same two least-period counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Prefixes
open Finset

open Periods
variable {x y n p z q m M l L : ℕ}

/-- The source need not belong to the cycle of the target. -/
theorem mark_cap (k : Lap z q) (band : OddBand z q l L)
    (hy : y ∈ vertices z q) (mark : Mark x y) : 9*x+2 ≤ L := by
  have odd := mark.1
  have top := k.top band hy
  rcases mark.nine with one | two | large
  · obtain ⟨a,ha,step⟩ := k.parent hy
    have cap := k.top band ha
    rw [shortcut] at step
    split at step <;> omega
  · exact le_trans two.ge (band y hy (by omega)).2
  · omega

theorem no_links (k : Lap z q)
    (left : OddBand n p m M) (right : OddBand z q l L)
    (lt : L < 9*m+2) : links (vertices n p) (vertices z q) = 0 := by
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  by_contra neq
  have mark := (flag_iff (k.unit_three hy) (x := x)).mp
    (show flag x y = 1 by have := flag_le x y; omega)
  have := (left x hx mark.1).1
  have := mark_cap k right hy mark
  omega

theorem higher_frequency (h : Lap n p) (k : Lap z q)
    (left : OddBand n p m M) (right : OddBand z q l L)
    (lt : q * oddSteps p n < p * oddSteps q z) : 9*m+2 ≤ L := by
  by_contra! small
  have eq := determinant h k
  rw [no_links k left right small] at eq
  omega

/-- A restriction on distinct periods, with no claim of equality of the cycles. -/
theorem common_clocks (h : Lap n p) (k : Lap z q)
    (left : OddBand n p m M) (right : OddBand z q m M)
    (narrow : M < 9*m+2) : p = q ∧ oddSteps p n = oddSteps q z := by
  have eq := determinant h k
  rw [no_links k left right narrow, no_links h right left narrow,
    Nat.add_zero, Nat.add_zero] at eq
  have pq : p ∣ q := (h.narrow_coprime left narrow).dvd_of_dvd_mul_right
    (eq.symm ▸ Nat.dvd_mul_right p (oddSteps q z) : p ∣ q * oddSteps p n)
  have qp : q ∣ p := (k.narrow_coprime right narrow).dvd_of_dvd_mul_right
    (eq ▸ Nat.dvd_mul_right q (oddSteps p n) : q ∣ p * oddSteps q z)
  have same := Nat.dvd_antisymm pq qp
  subst q
  exact ⟨rfl, Nat.mul_left_cancel h.long eq⟩

/-- The leading ternary word 10, counted over a full lap. -/
theorem starts_ten (h : Lap n p) :
    p + ∑ y ∈ vertices n p, hits 3 y 3 = 2 * oddSteps p n := by
  have one : Lap 1 2 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro a ha b hb eq
    have aa := mem_range.mp ha
    have bb := mem_range.mp hb
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
      first | rfl | exact absurd eq (by decide)
  have small (x : ℕ) (hx : x ∈ vertices n p) (y : ℕ) (hy : y ∈ vertices 1 2) :
      flag x y = 0 := by
    have band : OddBand 1 2 1 1 := by
      intro v hv hv'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have := mem_range.mp hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [orbit,shortcut] at *
    by_contra neq
    have f := (flag_iff (one.unit_three hy) (x := x)).mp
      (show flag x y = 1 by have := flag_le x y; omega)
    have := mark_cap one band hy f
    omega
  have zero : links (vertices n p) (vertices 1 2) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero (small x hx)
  have main : links (vertices 1 2) (vertices n p) =
      ∑ y ∈ vertices n p, hits 3 y 3 := by
    rw [links, vertices, sum_image one.simple]
    norm_num [sum_range_succ, orbit, shortcut, flag]
  have eq := determinant one h
  rwa [zero, Nat.add_zero, main, show oddSteps 2 1 = 1 by decide, Nat.mul_one] at eq

end Prefixes
end ConjectureLab.Collatz
