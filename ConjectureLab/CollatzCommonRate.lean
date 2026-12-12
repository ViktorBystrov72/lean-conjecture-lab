module

public import ConjectureLab.CollatzCriticalFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzDefectRecurrence

/-!
# One exponential rate for arbitrary intervals of doublings

The maxima of the errors on full intervals of exponents have the
same exponential growth rate as the binary costs of the worst
inverse times. The bounds hold uniformly in the start and interval.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n d b : ℕ} {r q : ℝ}

/-- The worst time with an unrestricted final start is at least
one plus the preceding time needed with a unit start. -/
theorem CoverAll.previous (h : CoverAll (d+1) b) : Supply d (b-1) := by
  intro x u
  obtain ⟨y,p⟩ := h x u
  obtain ⟨i,k,e,c⟩ := oddSteps_suffix (show d ≤ oddSteps b y by rw [p.2]; omega)
  have cnt := oddSteps_add i k y
  rw [← e,p.2,c] at cnt
  have unit := unit_target (t := i) (x := y) (by omega)
  have v : Path k d (orbit shortcut i y) x := by
    refine ⟨?_,c⟩
    rw [← shortcut_orbit_add,← e,p.1]
  have le := oddSteps_le i y
  have step := v.pad (i-1)
  rw [show i-1+k=b-1 by omega] at step
  exact ⟨_,scale_unit unit _,step⟩

theorem lower_clock (hd : 0 < d) : 2*critical^d ≤ (2:ℝ)^worst (d+1) := by
  have h := (worst_covers (d+1)).previous
  have le : critical^d ≤ (2:ℝ)^(worst (d+1)-1) := by
    by_contra! lt
    exact (lt_irrefl critical) (critical_lt_iff.mpr (h.beats hd critical_gt_three lt))
  have hi := (worst_bounds (d+1)).1
  apply (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ worst (d+1))]

theorem clock_and_error (pn : 0 < n) (hd : 0 < d) (b : ℕ) :
    ∃ i < width (d+1), 2*critical^d ≤ (2:ℝ)^worst (d+1) ∧
        (2:ℝ)^worst (d+1) ≤ 2*(defect (d+1) (2^(b+i)*n):ℝ) := by
  obtain ⟨i,hi,h⟩ := worst_witness pn (Nat.succ_pos d) b
  exact ⟨i,hi,lower_clock hd,by exact_mod_cast h⟩

/-- A constant times a strictly smaller exponential eventually fits
below the given base with no multiplicative constant. -/
private theorem absorb (p : 0 < r) (lt : r < q) (C : ℝ) :
    ∃ D : ℕ, ∀ d ≥ D, C*r^d ≤ q^d := by
  have g := (one_lt_div p).mpr lt
  obtain ⟨D,hd⟩ := pow_unbounded_of_one_lt C g
  refine ⟨D,fun d le => ?_⟩
  have a := hd.le.trans (pow_le_pow_right₀ g.le le)
  rwa [div_pow,le_div_iff₀ (by positivity)] at a

theorem upper_uniform (h : critical < q) :
    ∃ D : ℕ, ∀ d ≥ D, (2:ℝ)^worst d ≤ q^d ∧
      ∀ n : ℕ, 0 < n → (defect d n:ℝ) ≤ q^d := by
  obtain ⟨a,p,l,C,cp,cap⟩ := critical_lt_iff.mp h
  have a0 : 0 < a := by linarith
  obtain ⟨D,all⟩ := absorb a0 l (2*C)
  refine ⟨D+1,fun d hd => ?_⟩
  have le (n : ℕ) (pn : 0 < n) : 2*(defect d n:ℝ) ≤ q^d := by
    have hi := all d (by omega)
    linarith only [hi,cap d n pn]
  obtain ⟨i,_,low⟩ := worst_witness (by decide : 0 < 1) (by omega : 0 < d) 0
  have u : (2:ℝ)^worst d ≤ 2*(defect d (2^(0+i)*1):ℝ) := by exact_mod_cast low
  exact ⟨u.trans (le _ (by positivity)),fun n pn => by
    linarith only [le n pn,Nat.cast_nonneg (α := ℝ) (defect d n)]⟩

theorem lower_uniform (p : 0 < r) (l : r < critical) :
    ∃ D : ℕ, ∀ d ≥ D, r^d ≤ (2:ℝ)^worst d ∧
      ∀ n b : ℕ, 0 < n → ∃ i < width d, r^d ≤ (defect d (2^(b+i)*n):ℝ) := by
  obtain ⟨D,h⟩ := absorb p l r
  refine ⟨D+2,fun d hd => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have a := h k (by omega)
  have m : r^(k+1) ≤ critical^k := by rw [pow_succ']; exact a
  have z : (0:ℝ) ≤ critical^k := pow_nonneg (by linarith [critical_ge]) _
  refine ⟨m.trans ((by linarith : critical^k ≤ 2*critical^k).trans
    (lower_clock (by omega))),fun n b pn => ?_⟩
  obtain ⟨i,hi,c,e⟩ := clock_and_error pn (by omega : 0 < k) b
  exact ⟨i,hi,m.trans (le_of_mul_le_mul_left (c.trans e) (by norm_num))⟩

end
end Frontier
end ConjectureLab.Collatz
