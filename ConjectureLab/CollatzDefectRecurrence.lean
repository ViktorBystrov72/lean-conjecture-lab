module

public import ConjectureLab.CollatzWorstClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From worst inverse times to an error recurrence

Only the location of the last odd input enters the new error term.
Earlier terms are controlled by maximizing the preimage at the
preceding depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n m d t x y : ℕ}

theorem final_odd (h : oddSteps t y = d+1) :
    ∃ r < t, oddSteps r y = d ∧ orbit shortcut r y % 2 = 1 := by
  induction t with
  | zero => simp [oddSteps] at h
  | succ t ih =>
    rw [oddSteps_add t 1] at h
    rcases Nat.mod_two_eq_zero_or_one (orbit shortcut t y) with ev | od
    · simp only [oddSteps,ev,ite_true,Nat.add_zero] at h
      obtain ⟨r,l,p⟩ := ih h
      exact ⟨r,by omega,p⟩
    · simp only [oddSteps,od,one_ne_zero,ite_false,Nat.zero_add] at h
      exact ⟨t,by omega,by omega,od⟩

theorem increment (h : oddSteps t y = d+1) :
    2*orbit grow (d+1) y ≤ 6*orbit grow d y + 2^t := by
  obtain ⟨r,lt,c,od⟩ := final_odd h
  have e := restore r y
  rw [c] at e
  have a : 2^(r+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) lt
  rw [pow_succ] at a
  have step := grow_scale 1 r (orbit shortcut r y)
  change grow _ = 2^r*grow _ at step
  rw [grow_odd od] at step
  rw [grow_add,e]
  change 2*grow _ ≤ _
  rw [step]
  linarith only [a]

theorem representative (pn : 0 < n) (s : CoverAll (d+1) t) :
    ∃ y, orbit grow (d+1) y = orbit grow (d+1) n ∧
      2*orbit grow (d+1) y ≤ 6*orbit grow d y + 2^t := by
  by_cases div : 2^t ∣ orbit grow (d+1) n
  · obtain ⟨x,e⟩ := div
    have u : ¬3 ∣ x := fun a => unit_image pn d (e.symm ▸ dvd_mul_of_dvd_right a _)
    obtain ⟨y,p⟩ := s x u
    exact ⟨y,(image_of_path p).trans e.symm,increment p.2⟩
  · refine ⟨n,rfl,?_⟩
    have p := (Nat.mul_pos (Nat.pow_pos (by decide)) pn).trans_le (grow_lower n d)
    rw [grow_add] at div ⊢
    exact last_bit p div

theorem recurrence (pn : 0 < n) (d : ℕ) :
    ∃ y : ℕ, 0 < y ∧ 2*defect (d+1) n ≤ 6*defect d y + 2^worst (d+1) := by
  obtain ⟨y,e,a⟩ := representative pn (worst_covers (d+1))
  have py : 0 < y := by
    by_contra! h
    have z (j : ℕ) : orbit grow j 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => simpa [orbit,grow] using ih
    have pos := (Nat.mul_pos (Nat.pow_pos (by decide)) pn).trans_le (grow_lower n (d+1))
    rw [show y=0 by omega,z] at e
    omega
  refine ⟨y,py,?_⟩
  have prev := (rightmost_next d y).trans (le_rightmost ((rightmost_eq (d+1) y).trans e))
  have l := Nat.mul_le_mul_left (3^d) prev
  have b := defect_eq (d+1) n
  rw [pow_succ] at b
  linarith only [l,b,defect_eq d y,a,e]

/-- Twice the uniform error is bounded by a finite convolution of
the powers of three with the binary costs of inverse covers. -/
theorem finite_upper (pn : 0 < n) (d : ℕ) :
    2*defect d n ≤ ∑ i ∈ range d, 3^(d-1-i)*2^worst (i+1) := by
  induction d generalizing n with
  | zero =>
    have e := defect_eq 0 n
    rw [orbit,pow_zero,one_mul] at e
    have := rightmost_ge 0 n
    rw [range_zero,sum_empty]
    omega
  | succ d ih =>
    obtain ⟨y,p,b⟩ := recurrence pn d
    rw [sum_range_succ,Nat.succ_sub_one,Nat.sub_self,pow_zero,one_mul]
    apply b.trans
    apply Nat.add_le_add_right
    have w := Nat.mul_le_mul_left 3 (ih p)
    rw [← mul_assoc,mul_sum] at w
    apply w.trans
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [← mul_assoc,← pow_succ',show d-1-i+1=d-i by omega]

end
end Frontier
end ConjectureLab.Collatz
