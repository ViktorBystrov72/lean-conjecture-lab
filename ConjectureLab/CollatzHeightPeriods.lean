module

public import ConjectureLab.CollatzHeightEstimate
public import ConjectureLab.CollatzReturnTimes
import Mathlib.Tactic.Linarith

/-!
# Periods and the range of odd inputs

A full block bound shrinks the lattice strip. A candidate pair of
counts has to pay its exact logarithmic cost somewhere on the orbit.
Both tests below concern a return, which may traverse a cycle repeatedly.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Periods

variable {x H M k t d i j : ℕ}

/-- These coordinates give eleven pairs when the length is at most a trillion. -/
theorem High.refined_period (h : High (2^71) x k) (p : 0 < k) (w : k ≤ 10^12)
    (e : orbit step k x = x) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 5 ∧ i ≤ 2*j ∧ j ≤ i ∧
      k = 169239080334*i+17026679261*j ∧
      counts k x = (103768467013*i+10439860591*j,65470613321*i+6586818670*j) := by
  obtain ⟨i,j,a,b,l,_,z,c⟩ := h.period p w e
  have u := h.return_upper le_rfl c e
  have g := (cost_box (i:=i) (j:=j) rfl rfl).1
  push_cast at u
  have q : (1:ℝ) ≤ i := by exact_mod_cast a
  have v : 5*(j:ℝ) < 6*i := by linarith only [g,u,q]
  have r : 5*j < 6*i := by exact_mod_cast v
  exact ⟨i,j,a,b,by omega,by omega,z,c⟩

/-- A minimum on a closed positive segment is always odd. -/
theorem odd_minimum (p : 0 < k) (a : High 1 x k) (e : orbit step k x = x) :
    ∃ i < k, orbit step i x % 2 = 1 ∧ High (orbit step i x) x k := by
  obtain ⟨i,l,r⟩ := exists_min_image (range k) (fun i => orbit step i x)
    ⟨0,mem_range.mpr p⟩
  have f : High (orbit step i x) x k := by
    intro j u
    rcases u.eq_or_lt with rfl|v
    · rw [e]
      exact r 0 (mem_range.mpr p)
    exact r j (mem_range.mpr v)
  have s := mem_range.mp l
  refine ⟨i,s,?_,f⟩
  have b := a i s.le
  have c := f (i+1) s
  rw [travel] at c
  change orbit step i x ≤ step (orbit step i x) at c
  rw [step] at c
  split at c <;> omega

/-- Every one of the eleven possibilities needs a low odd input. -/
theorem High.low_odd (h : High (2^71) x k) (p : 0 < k) (w : k ≤ 10^12)
    (e : orbit step k x = x) :
    ∃ i < k, orbit step i x % 2 = 1 ∧ orbit step i x < 2^75 := by
  obtain ⟨i,j,a,_,l,_,_,c⟩ := h.refined_period p w e
  obtain ⟨s,b,o,f⟩ := odd_minimum p (fun i hi => (by decide : 1 ≤ 2^71).trans (h i hi)) e
  refine ⟨s,b,o,?_⟩
  by_contra! v
  have m : High (2^75) x k := fun i hi => v.trans (f i hi)
  have u := m.return_upper (by decide) c e
  have g := (cost_box (i:=i) (j:=j) rfl rfl).1
  push_cast at u
  have q : (1:ℝ) ≤ i := by exact_mod_cast a
  have r : (i:ℝ) ≤ 2*j := by exact_mod_cast l
  linarith only [u,g,q,r]

/-- The count pair is forced at this length. -/
theorem High.long_counts (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    counts 355504839929 x = (217976794617,137528045312) := by
  obtain ⟨i,j,a,b,l,r,z,c⟩ := h.refined_period (by decide) (by decide) e
  have u : i = 2 := by
    rcases lt_trichotomy i 2 with l'|m|r'
    · have v : i ≤ 1 := Nat.le_of_lt_succ l'
      linarith only [r,v,z]
    · exact m
    have v : 3 ≤ i := r'
    linarith only [v,z,Nat.zero_le j]
  have v : j = 1 := by linarith only [u,z]
  exact c.trans (by rw [u,v])

theorem High.high_odd (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    ∃ i < 355504839929, orbit step i x % 2 = 1 ∧ 31*2^71 < orbit step i x := by
  by_contra! m
  have v : OddCap (31*2^71) x 355504839929 := m
  have u := h.return_lower le_rfl (h.long_counts e) v e
  have g := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).2
  push_cast at u g
  linarith only [u,g]

/-- The exceptional close return from the lower strip also becomes
impossible above the next power of two, even with this tolerance. -/
theorem High.strong_separation (h : High (2^72) x k) (p : 0 < k) (w : k < 355504839929) :
    x+8600000000 < orbit step k x ∨ orbit step k x+8600000000 < x := by
  by_contra! e
  have b : High (2^71) x k := fun i hi =>
    (by decide : 2^71 ≤ (2:ℕ)^72).trans (h i hi)
  have c := (b.only_time p w (by omega) (by omega)).2
  have u := h.near_upper (by decide) c e.2
  have g := (cost_box (t:=114208327604) (d:=72057431991) (i:=1) (j:=1) rfl rfl).1
  push_cast at u g
  linarith only [u,g]

end ConjectureLab.Collatz.Returns
