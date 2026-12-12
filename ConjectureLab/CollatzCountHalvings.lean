module

public import ConjectureLab.CollatzCountDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Decrease the count gap using initial halvings

For two branches separated by g+1 odd inputs, compare the first
intercept multiplied by 3^(g+1) with the second intercept. Their
difference is unchanged by the common choice of higher bits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

variable {g a x y X Y z u v R h : ℕ}

/-- Absolute value of the scaled difference bounded by R. -/
def Close (g x y R : ℕ) :=
  3^g*x ≤ y+R ∧ y ≤ 3^g*x+R

/-- The gap is g+1. The available bound 2R-3^g is written without
subtraction. After the first extra odd input it will suffice to use R. -/
def Room (g x y R : ℕ) :=
  3^(g+1)*x+3^g ≤ y+2*R ∧ y+3^g ≤ 3^(g+1)*x+2*R

theorem Room.shift (b : Room g x y R) (a z : ℕ) :
    Room g (3^a*z+x) (3^(a+(g+1))*z+y) R := by
  unfold Room
  rw [pow_add 3 a]
  constructor <;> linarith only [b.1,b.2]

theorem Close.shift (b : Close g x y R) (a z : ℕ) :
    Close g (3^a*z+x) (3^(a+g)*z+y) R := by
  unfold Close
  rw [pow_add 3 a]
  constructor <;> linarith only [b.1,b.2]

theorem aligned (g a x y h z : ℕ) :
    3^g*(3^a*z+x) ≡ 3^(a+g)*z+y [MOD 2^h] ↔
    3^g*x ≡ y [MOD 2^h] := by
  rw [pow_add 3,mul_add,← mul_assoc,mul_comm (3^g) (3^a)]
  exact ⟨Nat.ModEq.add_left_cancel (Nat.ModEq.refl _),Nat.ModEq.add_left _⟩

theorem Room.after_halves {i w : ℕ} (b : Room g X Y R)
    (px : X=2^i*w) (py : Y=2^(i+1)*v)
    (odd : w%2=1) (f : shortcut w=u) : Close g u v R := by
  have q : 2*u=3*w+1 := by rw [← f]; simp [shortcut,odd]; omega
  have s := b.1
  have t := b.2
  rw [px,py,pow_succ,pow_succ] at s t
  have r : 3^g ≤ 2*R := by omega
  have l := Nat.mul_le_mul_right (2*R-3^g) (show 1 ≤ 2^i from Nat.two_pow_pos i)
  have w₀ : 2^i*3^g+2*R ≤ 2^i*(2*R)+3^g := by
    rw [one_mul,Nat.mul_sub] at l
    have := Nat.mul_le_mul_left (2^i) r
    omega
  have eq := congrArg (fun m => 2^i*3^g*m) q
  refine ⟨Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (i+1)),
    Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (i+1))⟩ <;>
    rw [pow_succ 2] <;> linarith only [s,t,eq,w₀,Nat.zero_le (2^i*3^g)]

/-- Force the higher count branch to halve long enough to let
the other branch take one odd step, and stop right there. -/
theorem cut (a : ℕ) (b : Room g x y R)
    (diff : ¬3^(g+1)*x ≡ y [MOD 2^h]) :
    ∃ z t u v, t ≤ h ∧ Path t 1 (3^a*z+x) u ∧
      Path t 0 (3^(a+(g+1))*z+y) v ∧ Close g u v R := by
  obtain ⟨z,e⟩ := select (a+(g+1)) y h 0
  let X := 3^a*z+x
  let Y := 3^(a+(g+1))*z+y
  have nc : ¬2^h ∣ X := by
    intro d
    exact diff ((aligned _ _ _ _ _ z).mp
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right d _)).trans e.symm))
  have nz : X ≠ 0 := by intro eq; exact nc (eq.symm ▸ dvd_zero _)
  obtain ⟨i,w,odd,l⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 2 (by decide)
  have lt : i+1 ≤ h := by
    by_contra! q
    rw [l] at nc
    exact nc (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _)
  obtain ⟨v,f⟩ : 2^(i+1) ∣ Y :=
    (Nat.pow_dvd_pow _ lt).trans (Nat.modEq_zero_iff_dvd.mp e)
  have o : w%2=1 := by omega
  have one : Path 1 1 w (shortcut w) := by simp [Path,orbit,oddSteps,o]
  refine ⟨z,i+1,shortcut w,v,lt,?_,?_,(b.shift a z).after_halves l f o rfl⟩
  · change Path _ _ X _
    rw [l]
    exact (halves i w).join one
  · change Path _ _ Y _
    rw [f]
    exact halves _ _

end
end Fusion
end ConjectureLab.Collatz
