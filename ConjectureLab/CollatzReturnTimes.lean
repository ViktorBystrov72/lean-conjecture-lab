module

public import ConjectureLab.CollatzReturnLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The only close return time in a longer window

The two counts describe *ordinary* Collatz steps. For a genuine return
the same linear inequalities restrict all periods up to one trillion
to a list of seventeen pairs, which need not be realizable.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Periods

variable {x y i j t d k : ℕ}

private theorem split_cost
    (a : t = 103768467013*i + 10439860591*j)
    (b : d = 65470613321*i + 6586818670*j) :
    2^71 * gap t d = i*(2^71 * gap 103768467013 65470613321) +
      j*(2^71 * gap 10439860591 6586818670) := by
  rw [a,b]
  unfold gap
  push_cast
  ring

/-- This form is useful for a whole interval of possible return times. -/
theorem cost_box (a : t = 103768467013*i + 10439860591*j)
    (b : d = 65470613321*i + 6586818670*j) :
    23902553858*(j:ℝ)-10890332519*i ≤ 2^71 * gap t d ∧
    2^71 * gap t d ≤ 23902553859*(j:ℝ)-10890332518*i := by
  rw [split_cost a b]
  obtain ⟨p,q,r,s⟩ := basis_cost
  have u := (Nat.cast_nonneg i : (0:ℝ) ≤ i)
  have v := (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p.le u,mul_le_mul_of_nonneg_left r.le v]
  linarith only [mul_le_mul_of_nonneg_left q.le u,mul_le_mul_of_nonneg_left s.le v]

/-- In this window even an inexact return forces the entire count pair. -/
theorem High.only_time (h : High (2^71) x k) (p : 0 < k) (w : k < 355504839929)
    (l : orbit step k x ≤ x+10000000000) (r : x ≤ orbit step k x+10000000000) :
    k = 186265759595 ∧ counts k x = (114208327604,72057431991) := by
  obtain ⟨t,d,c⟩ : ∃ t d, counts k x = (t,d) := ⟨_,_,rfl⟩
  obtain ⟨i,j,hi,hj,a,b⟩ := h.coordinates p c (by omega) (by omega)
  have e := duration c
  have m : i = 1 := by omega
  have s := (h.strip (by decide) c l r).2
  have f := (cost_box a b).1
  rw [b,m] at s f
  push_cast at s f
  have n : j < 2 := by
    by_contra! q
    have v : (2:ℝ) ≤ j := by exact_mod_cast q
    linarith only [s,f,v]
  have u : j = 1 := by omega
  rw [c]
  exact ⟨by omega,Prod.ext (by simp; omega) (by simp; omega)⟩

/-- A close return at the exceptional time must dip below the next power of two. -/
theorem High.next_floor (h : High (2^72) x k) (p : 0 < k) (w : k < 355504839929) :
    x+2000000000 < orbit step k x ∨ orbit step k x+2000000000 < x := by
  by_contra! e
  have b : High (2^71) x k := fun i hi =>
    (by decide : 2^71 ≤ (2:ℕ)^72).trans (h i hi)
  have c := (b.only_time p w (by omega) (by omega)).2
  have s := (h.strip (by decide) c e.1 e.2).2
  have f := (cost_box (t:=114208327604) (d:=72057431991) (i:=1) (j:=1) rfl rfl).1
  push_cast at s f
  linarith only [s,f]

/-- The criterion concerns a return, not necessarily a first return. -/
theorem High.period (h : High (2^71) x k) (p : 0 < k) (w : k ≤ 10^12)
    (e : orbit step k x = x) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 5 ∧ 4*i ≤ 9*j ∧ 100*j ≤ 151*i ∧
      k = 169239080334*i+17026679261*j ∧
      counts k x = (103768467013*i+10439860591*j,65470613321*i+6586818670*j) := by
  obtain ⟨t,d,c⟩ : ∃ t d, counts k x = (t,d) := ⟨_,_,rfl⟩
  obtain ⟨i,j,hi,hj,a,b⟩ := h.coordinates p c (by omega) (by omega)
  have u := duration c
  obtain ⟨l,r⟩ := h.strip (r:=0) (by decide) c (by omega) (by omega)
  obtain ⟨f,g⟩ := cost_box a b
  rw [b] at r f
  push_cast at l r
  have v : 4*(i:ℝ) ≤ 9*j := by linarith only [l,g,Nat.cast_nonneg (α:=ℝ) j]
  have z : 100*(j:ℝ) ≤ 151*i := by linarith only [r,f,Nat.cast_nonneg (α:=ℝ) i]
  refine ⟨i,j,hi,by norm_num at w; omega,by exact_mod_cast v,by exact_mod_cast z,by omega,?_⟩
  rw [c,a,b]

/-- Within this many observations, three hits in a short spatial interval
are impossible, even if the repeated values are allowed to coincide. -/
theorem High.no_three (h : High (2^71) x k) (p : 0 < i) (a : i < k)
    (w : k < 355504839929) (l : y ≤ x) (r : x ≤ y+10000000000)
    (m : y ≤ orbit step i x) (n : orbit step i x ≤ y+10000000000)
    (b : y ≤ orbit step k x) (c : orbit step k x ≤ y+10000000000) : False := by
  have f : High (2^71) x i := fun j hj => h j (by omega)
  have u := (f.only_time p (by omega) (by omega) (by omega)).1
  have v := (h.only_time (by omega) w (by omega) (by omega)).1
  omega

end ConjectureLab.Collatz.Returns
