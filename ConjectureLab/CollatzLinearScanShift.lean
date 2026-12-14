module

public import ConjectureLab.CollatzOccupancyTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing a normalized survival factor around a cycle

Start at the current state and stop after d odd inputs.
An initial halving has no effect on the normalized factor.
A full cycle permutes the states, so the shift identity
also holds when summing over odd inputs alone.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

def retained (d x : ℕ) : ℝ := x * weight d x

def stock (n P d : ℕ) := ∑ x ∈ odds n P, retained d x

def load (n P d : ℕ) := ∑ x ∈ odds n P, weight d x

theorem retained_even (e : x%2 = 0) (d : ℕ) :
    retained d (shortcut x) = retained d x := by
  have b : x = 2^1*shortcut x := by simp [shortcut,e]; omega
  conv => rhs; rw [b]
  rw [retained,retained,weight_eq,weight_eq,grow_scale]
  push_cast
  ring

theorem shift_all (h : Lap n P) (f : ℕ → ℝ) :
    ∑ x ∈ vertices n P, f (shortcut x) = ∑ x ∈ vertices n P, f x := by
  rw [vertices,sum_image h.simple,sum_image h.simple,← sub_eq_zero,← sum_sub_distrib]
  have b (i : ℕ) : shortcut (orbit shortcut i n) = orbit shortcut (i+1) n := by
    rw [shortcut_orbit_add]
    rfl
  simp_rw [b]
  rw [sum_range_sub (fun i => f (orbit shortcut i n)),h.loop]
  exact sub_self _

theorem shift_odds (h : Lap n P) (d : ℕ) :
    ∑ x ∈ odds n P, retained d (shortcut x) = stock n P d := by
  rw [stock,odds,← sub_eq_zero,← sum_sub_distrib,sum_filter]
  have b (x : ℕ) :
      (if x%2≠0 then retained d (shortcut x) - retained d x else 0) =
       retained d (shortcut x) - retained d x := by
    split
    · rfl
    rw [retained_even (by omega),sub_self]
  simp_rw [b]
  rw [sum_sub_distrib,shift_all h,sub_self]

end
end LinearScan
end ConjectureLab.Collatz
