module

public import ConjectureLab.CollatzMarkerTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two endpoint comparisons on a shortcut segment

Close a stretch of true steps by any inequality that controls both
endpoint coordinates with the remaining powers. Restricting to an
interior interval preserves both comparisons.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {x y z k d j f p u q : ℕ}

/-- A comparison of lower and upper endpoints over a stretch, with a
binary length and a number of factors of three. -/
structure Bounds (x y k d : ℕ) : Prop where
  lower : 3^d*x ≤ 2^k*y
  upper : 3^d*(x+1) ≤ 2^k*(y+1)

theorem Bounds.then_bounds (a : Bounds x y k d) (b : Bounds y z j f) :
    Bounds x z (k+j) (d+f) := by
  have h {s t w : ℕ} (l : 3^d*s ≤ 2^k*t) (r : 3^f*t ≤ 2^j*w) :
      3^(d+f)*s ≤ 2^(k+j)*w := by
    rw [pow_add,pow_add]
    nlinarith only [Nat.mul_le_mul_left (3^f) l,Nat.mul_le_mul_left (2^k) r]
  exact ⟨h a.lower b.lower,h a.upper b.upper⟩

theorem transfer (x k : ℕ) :
    Bounds x (orbit shortcut k x) k (oddSteps k x) := by
  induction k generalizing x with
  | zero => constructor <;> simp [orbit,oddSteps]
  | succ k ih =>
    have step : Bounds x (shortcut x) 1 (oddSteps 1 x) := by
      constructor <;> simp only [oddSteps,shortcut,Nat.zero_add,pow_one] <;>
        split <;> simp only [pow_one,pow_zero,one_mul] <;> omega
    have h := step.then_bounds (ih (shortcut x))
    rw [Nat.add_comm 1,Nat.add_comm (oddSteps 1 x)] at h
    simp only [oddSteps,Nat.zero_add,orbit] at h ⊢
    exact h

/-- The remaining binary and ternary factors close the comparisons
back to the starting value. -/
structure Window (p u x k : ℕ) : Prop where
  length : k ≤ p
  count : oddSteps k x ≤ u
  close : Bounds (orbit shortcut k x) x (p-k) (u-oddSteps k x)

theorem cycle_window (loop : orbit shortcut p x = x) :
    Window p (oddSteps p x) x p := by
  refine ⟨le_rfl,le_rfl,?_⟩
  rw [loop,Nat.sub_self,Nat.sub_self]
  constructor <;> simp

theorem Window.prefix (a : Window p u x k) (le : j ≤ k) : Window p u x j := by
  have eq := oddSteps_add j (k-j) x
  rw [Nat.add_sub_of_le le] at eq
  have b := a.count
  have h := transfer (orbit shortcut j x) (k-j)
  rw [← shortcut_orbit_add,Nat.add_sub_of_le le] at h
  have res := h.then_bounds a.close
  rw [show k-j+(p-k) = p-j by have := a.length; omega,
    show oddSteps (k-j) (orbit shortcut j x) + (u-oddSteps k x) = u-oddSteps j x by omega] at res
  exact ⟨le.trans a.length,by omega,res⟩

theorem Window.skip (a : Window p u x k) (le : j ≤ k) :
    Window p u (orbit shortcut j x) (k-j) := by
  have eq := oddSteps_add j (k-j) x
  rw [Nat.add_sub_of_le le] at eq
  have b := a.count
  have e := a.length
  refine ⟨by omega,by omega,?_⟩
  rw [← shortcut_orbit_add,Nat.add_sub_of_le le]
  have res := a.close.then_bounds (transfer x j)
  rw [show p-k+j=p-(k-j) by omega,
    show u-oddSteps k x+oddSteps j x=u-oddSteps (k-j) (orbit shortcut j x) by omega] at res
  exact res

theorem Window.slice (a : Window p u x k) (le : j ≤ q) (hi : q ≤ k) :
    Window p u (orbit shortcut j x) (q-j) := (a.prefix hi).skip le

theorem Return.window {l : ℕ} (a : Return p u x k l y) :
    Window p u (shortcut x) (k-1) := by
  have pos : 0 < k := by
    by_contra! h
    have e := a.segment.1
    rw [Nat.eq_zero_of_le_zero h,orbit] at e
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos l)
    have := a.low
    omega
  have len := a.length
  have endpt : orbit shortcut (k-1) (shortcut x) = y := by
    change orbit shortcut ((k-1)+1) x = y
    rw [Nat.sub_add_cancel pos,a.segment.1]
  have num : u = oddSteps (k-1) (shortcut x)+1 := by
    have h := a.segment.2
    conv at h => lhs; arg 1; rw [← Nat.sub_add_cancel pos]
    simpa only [oddSteps,a.odd,ite_eq_right (by decide : ¬(1:ℕ)=0)] using h.symm
  refine ⟨by omega,by omega,?_⟩
  rw [endpt,show p-(k-1) = l+1 by omega,show u-oddSteps (k-1) (shortcut x) = 1 by omega]
  have e : 2*shortcut x = 3*x+1 := by simp [shortcut,a.odd]; have := a.odd; omega
  have h := a.high
  have z := Nat.one_lt_two_pow (show l ≠ 0 by have := a.tail; omega)
  have g := congrArg (fun j => 2^l*j) e
  constructor <;> rw [pow_succ 2,pow_one] <;> nlinarith only [g,h,z]


end
end Markers
end ConjectureLab.Collatz
