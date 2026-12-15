module

public import ConjectureLab.CollatzTiltRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering every sufficiently large bit length for each prescribed exponent
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def cutoff (q : ℕ) := 2^500 + 100*q + 100
def threshold (q : ℕ) := (cutoff q)^((cutoff q)^2)+1

theorem parameter (h : threshold q ≤ n) :
    ∃ j, cutoff q < j ∧ (j-1)^((j-1)^2) < n ∧ n ≤ j^(j^2) := by
  have a : ∃ i : ℕ, n ≤ i^(i^2) :=
    ⟨n+1,(Nat.le_succ n).trans (Nat.le_self_pow (by positivity) _)⟩
  let m := Nat.find a
  have v : n ≤ m^(m^2) := Nat.find_spec a
  have r : cutoff q < m := by
    by_contra! b
    have p : 0 < cutoff q := by unfold cutoff; omega
    have g := (Nat.pow_le_pow_left b (m^2)).trans
      (Nat.pow_le_pow_right p (Nat.pow_le_pow_left b 2))
    exact (show (cutoff q)^((cutoff q)^2) < n from h).not_ge (v.trans g)
  exact ⟨m,r,lt_of_not_ge (Nat.find_min a (show m-1 < m by omega)),v⟩

theorem previous (p : 100 ≤ j) (e : 100*q ≤ j) :
    j^(17*j*q) ≤ (j-1)^((j-1)^2) := by
  have b : 1 ≤ j-1 := by omega
  have c : j ≤ (j-1)^2 := by
    have g : j=(j-1)+1 := by omega
    nlinarith only [g,show 99 ≤ j-1 by omega]
  refine (Nat.pow_le_pow_left c _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right b
  have f : (j-1)+1 = j := by omega
  have v : (j-1)^2 + 2*j = j^2+1 := by nlinarith only [f]
  linarith only [v,Nat.mul_le_mul_left j e,Nat.mul_le_mul_left j p,Nat.zero_le j]

theorem time_power (h : j^(17*j*q) ≤ n) : time n j ^ q ≤ n^(q+1) := by
  rw [time,mul_pow,← pow_mul,pow_succ n]
  exact Nat.mul_le_mul_left _ h

theorem choose_scale (p : 0 < q) (e : threshold q ≤ n) :
    ∃ j, 2^500 ≤ j ∧ j^(10*j) ≤ n ∧ n ≤ j^(j^2) ∧ time n j ^ q ≤ n^(q+1) := by
  obtain ⟨j,h,w,a⟩ := parameter e
  unfold cutoff at h
  have v := (previous (by omega : 100 ≤ j) (by omega : 100*q ≤ j)).trans w.le
  have t : 10*j ≤ 17*j*q := by
    exact le_trans (by omega : 10*j ≤ 17*j) (Nat.le_mul_of_pos_right _ p)
  exact ⟨j,by omega,(Nat.pow_le_pow_right (by omega) t).trans v,a,time_power v⟩

end
end ConjectureLab.Collatz.Tilt
