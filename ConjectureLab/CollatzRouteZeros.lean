module

public import ConjectureLab.CollatzRouteTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero runs and the number of subsequent digits to read
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def readout (H : ℕ) := H.log2 + 4

theorem readout_mono (le : i ≤ j) : readout i ≤ readout j := by
  unfold readout
  simp only [Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right le) _

theorem readout_min (H : ℕ) : 4 ≤ readout H := Nat.le_add_left _ _

theorem readout_pow (H : ℕ) : H < 2^readout H :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold readout; omega))

theorem zero_run (l : w.length ≤ n) (h : (2:ℤ)^width w ∣ rep n x) :
    digits n x w = List.replicate w.length 0 ∧
      2^width w * rep (n-w.length) (ancestor n x w) = rep n x := by
  induction w generalizing n x with
  | nil => simp [digits,ancestor,width]
  | cons c w ih =>
    rw [List.length_cons] at l
    rw [width,pow_add] at h
    have q : (2:ℤ)^span c ∣ rep n x := (dvd_mul_right _ _).trans h
    have e := zero_step (by omega) q
    have a := ih (n := n-1) (x := parent n x c) (by omega)
      ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^span c ≠ 0)).mp (by rw [e]; exact h))
    rw [List.length_cons,List.replicate_succ,digits,(zero_iff (by omega)).mpr q,
      a.1,width,pow_add,ancestor,show n-(w.length+1)=n-1-w.length by omega,mul_assoc,a.2,e]
    exact ⟨rfl,rfl⟩

theorem no_wrap (l : w.length ≤ n) (h : width w ≤ height n x) :
    digits n x w = List.replicate w.length 0 ∧
      2^width w * rep (n-w.length) (ancestor n x w) = rep n x :=
  zero_run l ((pow_dvd_pow (2:ℤ) h).trans (height_dvd n x))

theorem zeros_dvd (e : digits n x w = List.replicate w.length 0) :
    (2:ℤ)^width w ∣ rep n x := by
  induction w generalizing n x with
  | nil => simp [width]
  | cons c w ih =>
    simp only [digits,List.length_cons,List.replicate_succ,List.cons.injEq] at e
    have h := carry_eq n x c
    rw [e.1,mul_zero,add_zero] at h
    rw [width,pow_add,← h]
    exact mul_dvd_mul_left _ (ih e.2)

def marks (u : List ℤ) := (u.filter (· != 0)).length

theorem marks_add (u v : List ℤ) : marks (u++v) = marks u + marks v := by
  simp [marks]

theorem marks_zero (j : ℕ) : marks (List.replicate j 0) = 0 := by
  induction j <;> simp_all [List.replicate_succ,marks]

theorem unmarked (u : List ℤ) (h : marks u = 0) : u = List.replicate u.length 0 := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    by_cases a : e = 0
    · subst e
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons 0) (ih (by simpa [marks] using h))
    simp [marks,a] at h

theorem mark_present (g : x ∈ active b n) (l : height n x < width w) :
    1 ≤ marks (digits n x w) := by
  by_contra! a
  have f := unmarked _ (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a))
  rw [digits_length] at f
  exact l.not_ge (height_max g _ (zeros_dvd f))

end
end ConjectureLab.Collatz.Route
