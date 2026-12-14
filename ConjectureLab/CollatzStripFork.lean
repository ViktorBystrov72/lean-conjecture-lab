module

public import ConjectureLab.CollatzStripRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The only additional branch below an odd predecessor

A return on the doubling chain may have an odd predecessor that
still admits a doubling. The next doubling is impossible, even if
we insert one or more odd predecessors first.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def Fork (a b z x : ℕ) : Prop :=
  3^(b+1) * (x+1) = 2^b * (2^(a+2)*z+1)

theorem fork_iff : Fork a b z x ↔ ∃ y, Run 1 y (2^a*z) ∧ Run b x (2*y) := by
  have eq (y : ℕ) (h : Run 1 y (2^a*z)) :
      3 * (2*y+1) = 2^(a+2)*z+1 := by
    rw [Run,pow_one,pow_one] at h
    rw [pow_add]
    nlinarith only [h]
  constructor
  · intro e
    have dv : 3 ∣ 2^(a+2)*z+1 := by
      apply ((show Nat.Coprime 3 2 by decide).pow_right b).dvd_of_dvd_mul_left
      rw [← show _ = 2^b*(2^(a+2)*z+1) from e]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b+1 ≠ 0)) _
    rw [pow_add,show (2:ℕ)^2=4 by rfl,mul_right_comm] at dv
    obtain ⟨y,hy⟩ : ∃ y, Run 1 y (2^a*z) := by
      simp only [Run,pow_one]
      obtain ⟨m,hm⟩ := dv
      exact ⟨(m-1)/2,by omega⟩
    refine ⟨y,hy,?_⟩
    rw [Fork,pow_succ',mul_assoc,← eq y hy,mul_left_comm (2^b)] at e
    exact Nat.eq_of_mul_eq_mul_left (by decide) e
  · rintro ⟨y,hy,h⟩
    rw [Fork,pow_succ',mul_assoc,← eq y hy,mul_left_comm (2^b)]
    exact congrArg (fun n => 3*n) h

theorem Strip.side (h : Strip p u z) (l : 2^(a+2)*excess p u z < 2^p)
    (r : Run 1 y (2^a*z)) :
    Trail p u (2*y) (a+2) z ∧ oddSteps (a+2) (2*y) = 1 ∧ 2^p < 2*excess p u (2*y) := by
  have lt : 4 * excess p u (2^a*z) < 2^p := by
    rw [excess_scale]
    rw [pow_add] at l
    nlinarith only [l]
  have sm : 2^a * excess p u z < 2^p := by rw [excess_scale] at lt; omega
  obtain ⟨tr,c⟩ := h.divide sm
  obtain ⟨o,q⟩ := run_next.mp r
  rw [run_zero] at q
  have g : Strip p u (shortcut y) := q.symm ▸ tr.first
  have hy := g.back_odd o
  have low := (g.back_half o).mpr (by rw [q]; exact lt)
  have d := hy.twice.mpr low
  have e : shortcut (2*y) = y := by simp [shortcut]
  have t : Trail p u (shortcut y) a z := by rw [q]; exact tr
  have m : Trail p u (shortcut (2*y)) (a+1) z := by rw [e]; exact t.prepend hy
  refine ⟨m.prepend d,?_,?_⟩
  · simp only [oddSteps,e,o,q,c,show 2*y%2=0 by omega]
    decide
  · have g' : excess p u (2*y) = 2 * excess p u y := by
      simpa only [pow_one] using excess_scale p u y 1
    rw [g']
    have := g.back_high o
    omega

theorem Fork.trace (f : Fork a b z x) (h : Strip p u z)
    (l : 2^(a+2)*excess p u z < 2^p) :
    Trail p u x (b+(a+2)) z ∧ oddSteps (b+(a+2)) x = b+1 ∧
    2^p ≤ 2*excess p u x := by
  obtain ⟨y,r,s⟩ := fork_iff.mp f
  obtain ⟨v,c,hi⟩ := h.side l r
  obtain ⟨w,d⟩ := s.from_end v.first
  refine ⟨w.join v,?_,?_⟩
  · rw [oddSteps_add,d,show orbit shortcut b x = 2*y from w.endpt,c]
  · cases b with
    | zero =>
      rw [run_zero] at s
      exact s.symm ▸ hi.le
    | succ b =>
      obtain ⟨o,s'⟩ := run_next.mp s
      have g := (s'.from_end v.first).1.first
      apply le_of_not_gt
      intro sm
      have := (g.back_half o).mp sm
      cases b with
      | zero => rw [run_zero] at s'; rw [s'] at this; omega
      | succ b => have := s'.quarter v.first; omega

end
end PrefixForest
end ConjectureLab.Collatz
