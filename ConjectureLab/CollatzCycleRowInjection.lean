module

public import ConjectureLab.CollatzCycleRowGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Distinct odd starts on cycles give distinct targets

Two odd periodic starts can reach a common point with the
same odd count only if they agree. The statement allows the
two arrival times to be different.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

open Savings

theorem odd_arrival_le (px : x ∈ periodicPoints) (pz : z ∈ periodicPoints)
    (oz : z%2≠0) (a : Path t d x y) (b : Path r d z y) : r ≤ t := by
  by_contra! l
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le l.le
  have g : r = i+t := by omega
  have eq : orbit shortcut i z = x := by
    apply (periodic_track.iterate t).2 ((periodic_track.iterate i).1 pz) px
    rw [← shortcut_orbit_add,← g,b.1,a.1]
  have h := b.2
  rw [g,oddSteps_add,eq,a.2] at h
  have c : oddSteps 1 z = 1 := by simp [oddSteps,oz]
  have := oddSteps_mono (by omega : 1 ≤ i) z
  omega

theorem odd_arrival (px : x ∈ periodicPoints) (pz : z ∈ periodicPoints)
    (ox : x%2≠0) (oz : z%2≠0) (a : Path t d x y) (b : Path r d z y) : x = z := by
  have e := (odd_arrival_le pz px ox b a).antisymm (odd_arrival_le px pz oz a b)
  apply (periodic_track.iterate t).2 px pz
  rw [a.1,e,b.1]

theorem charge_to_block (pd : 0 < d) (px : 0 < x) (b : x < 2^d) :
    ∃ y ∈ block d, (∃ t, Path t d x y) ∧ weight d x ≤ best y d / y := by
  obtain ⟨t,y,r⟩ := read_exists px d
  have p := Frontier.path_to_odd px r.1 r.2
  have dt := p.2.ge.trans (oddSteps_le _ _)
  have low := shortcut_block_lt (show x < 2^t*1 by
    rw [mul_one]
    exact b.trans_le (Nat.pow_le_pow_right (by decide) dt))
  rw [p.1,p.2,mul_one] at low
  refine ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr low,r.unit px pd⟩,r.2⟩,⟨t,p⟩,?_⟩
  rw [path_weight p]
  exact div_le_div_of_nonneg_right (gain_le p) (by positivity)

theorem sum_in_row {s : Finset ℕ} (pd : 0 < d)
    (hyp : ∀ x ∈ s, x ∈ periodicPoints ∧ x%2≠0 ∧ x < 2^d) :
    ∑ x ∈ s, weight d x ≤ row d := by
  classical
  have chooseY (x) (hx : x ∈ s) := charge_to_block pd
    (show 0 < x by have := (hyp x hx).2.1; omega) (hyp x hx).2.2
  choose! Y h using chooseY
  apply sum_le_sum_of_injOn Y
  · intro x hx z hz e
    obtain ⟨t,a⟩ := (h x hx).2.1
    obtain ⟨r,b⟩ := (h z hz).2.1
    rw [e] at a
    exact odd_arrival (hyp _ hx).1 (hyp _ hz).1 (hyp _ hx).2.1 (hyp _ hz).2.1 a b
  · exact image_subset_iff.mpr fun _ hx => (h _ hx).1
  · exact fun _ hx => (h _ hx).2.2
  · exact fun y _ _ => div_nonneg (best_pos y d).le (by positivity)

end
end CycleRows
end ConjectureLab.Collatz
