module

public import ConjectureLab.CollatzIncrementStable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive contribution at every finite depth
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem run_survives (r : 2^(d+1) ∣ x+1) : ¬Drop d x := by
  have b : 2^d ∣ x+1 := (Nat.pow_dvd_pow 2 (Nat.le_succ d)).trans r
  have p : 0 < x := by
    have a := Nat.le_of_dvd (Nat.succ_pos x) r
    rw [pow_succ] at a
    have := Nat.two_pow_pos d
    omega
  have o : ¬2 ∣ orbit shortcut d x := by
    have g := shortcut_odd_run b
    obtain ⟨j,h⟩ := r
    rw [h,pow_succ] at g
    have u : orbit shortcut d x+1 = 2*(3^d*j) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
      rw [g]
      ring
    omega
  intro drop
  obtain ⟨k,y,lt,e⟩ := (drop_iff p).mp drop
  have a := restore d x
  rw [oddSteps_run b] at a
  have py := (show Same (2^k*x) y from ⟨d,by rw [grow_scale,e]⟩).pos (by positivity)
  rw [a,← mul_assoc,← pow_add] at e
  have f := path_to_odd py e o
  have l := (meeting_odd_run_bounds b f.1.symm).1
  rw [f.2] at l
  have := Nat.lt_of_mul_lt_mul_left l
  rw [mul_comm] at lt
  exact (not_lt_of_ge ((Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp (by omega))) lt

theorem run_rate (p : 1 < x) (r : 2^(d+2) ∣ x+1) : rate d x = 1/x := by
  obtain ⟨j,e⟩ := r
  have h : x+1 = 2*(2^(d+1)*j) := by rw [e,pow_succ',mul_assoc]
  have o : ¬2 ∣ x := by omega
  have a : Live d x := ⟨p,o,run_survives ⟨j,e⟩⟩
  have b : 2^(d+1) ∣ shortcut x + 1 := by
    refine ⟨3*j,?_⟩
    rw [shortcut,ite_eq_right (by omega : x%2≠0),mul_left_comm]
    omega
  have f : grow x = 2^1*shortcut x := by rw [grow_odd (by omega),shortcut]; split <;> omega
  have h : ¬Drop d (grow x) := by
    rw [f,drop_scale (by rw [shortcut]; split <;> omega)]
    exact run_survives b
  rw [rate,ite_eq_left a,increment,unchanged.mpr h,grow_odd (by omega : x%2=1)]
  push_cast
  rw [add_sub_cancel_left,max_eq_right (by positivity)]

def runStart (d : ℕ) := 2^(d+2)-1

theorem run_positive (d : ℕ) : 0 < rate d (runStart d) := by
  have a := Nat.two_pow_pos d
  unfold runStart
  rw [run_rate (by rw [pow_add]; omega) (by rw [Nat.sub_add_cancel (Nat.two_pow_pos _)])]
  have : 0 < 2^(d+2)-1 := by rw [pow_add]; omega
  positivity

end
end ConjectureLab.Collatz.Increments
