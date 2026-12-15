module

public import ConjectureLab.CollatzDualTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive odd inputs followed by a prescribed power of two
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Delays

theorem lift_three (h : 3^(d+1) ∣ y+1) : 3^(d+1+1) ∣ y^3+1 := by
  have c := (dvd_pow_self 3 (Nat.succ_ne_zero d)).trans h
  have g : y ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
  have w : y ≡ y^2+1 [MOD 3] := g.trans ((by decide : 2 ≡ 2^2+1 [MOD 3]).trans
    ((g.pow 2).add_right 1).symm)
  have l : y ≤ y^2+1 := by nlinarith
  have e : (y+1)*(y^2+1-y) = y^3+1 := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [← e,pow_succ 3 (d+1)]
  exact Nat.mul_dvd_mul h ((Nat.modEq_iff_dvd' l).mp w)

theorem exponent (d m : ℕ) : 3^(d+1) ∣ 2^((2*m+1)*3^d)+1 := by
  induction d with
  | zero =>
    rw [pow_zero,mul_one,pow_succ 2,pow_mul 2]
    change 3 ∣ 4^m*2+1
    have h : 4^m ≡ 1 [MOD 3] := by
      simpa using (show 4 ≡ 1 [MOD 3] by decide).pow m
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_right 2).add_right 1).trans (by decide))
  | succ d ih =>
    rw [pow_succ 3 d,← mul_assoc,pow_mul 2]
    exact lift_three ih

structure Seed (x t d : ℕ) : Prop where
  clock : Clock x t d
  eq : 3^d*(x+1) = 2^t+2^d

theorem seed (l : 2 ≤ b) (g : 3^d ∣ 2^b+1) : ∃ x, Seed x (d+b) d := by
  obtain ⟨m,e⟩ := g
  have u : 0 < m := by
    by_contra! a
    simp [show m=0 by omega] at e
  let x := 2^d*m-1
  have v : x+1 = 2^d*m := Nat.sub_add_cancel (Nat.mul_pos (by positivity) u)
  have w : 3^d*(x+1)=2^(d+b)+2^d := by
    rw [v,mul_left_comm,← e,mul_add,mul_one,pow_add]
  have p : 0 < x := by
    by_contra! z
    rw [show x=0 by omega,zero_add,mul_one] at w
    rw [show d=0 by
      have h := Nat.le_mul_of_pos_right (2^d) u
      have : 2^d ≤ 2^0 := by omega
      exact Nat.eq_zero_of_le_zero ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this)] at w
    simp at w
  have r : 2^d ∣ x+1 := ⟨m,v⟩
  have k : orbit grow d x = 2^(d+b) := by
    have y := restore d x
    rw [oddSteps_run r] at y
    have f := shortcut_odd_run r
    rw [w,mul_add,mul_one,← y] at f
    omega
  have path : Path (d+b) d x 1 := Frontier.path_to_odd p (by rw [k,mul_one]) (by decide)
  have h : oddSteps (d+b-2) x=d := le_antisymm
    ((oddSteps_mono (by omega : d+b-2 ≤ d+b) x).trans_eq path.2)
    ((oddSteps_run r).symm.trans_le (oddSteps_mono (by omega) x))
  exact ⟨x,⟨p,k,fun _ => earlier_impossible p k h⟩,w⟩

end
end ConjectureLab.Collatz.BinaryReadings
