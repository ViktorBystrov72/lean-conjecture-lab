module

public import ConjectureLab.CollatzMarkerMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A two-sided band for the minimum of a return

The exact halving at the minimum bounds its size from below.
The discrepancy on the shortcut segment bounds it from above.
The two inequalities involve only the integer gap and the counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {X : ℕ → ℕ} {x m k i p u l y j : ℕ}

theorem Lap.half (a : Lap X p u) (lt : j < p)
    (prev : X j = 2*m) (next : X (j+1) = m) :
    2*3^u*(m+1) ≤ 2^p*(2*m+1) := by
  obtain ⟨s,d,b,e,t⟩ := a.slice lt le_rfl
  obtain ⟨w,f,c,g,h⟩ := a.slice (Nat.zero_le j) lt.le
  rw [a.loop] at t
  have path := t.then_path h
  rw [next,prev] at path
  rw [a.total,weight_next,prev,next,show rise (2*m) m = 0 by simp [rise]] at e
  rw [show weight X 0 = 0 by simp [weight]] at g
  have eq : d+f = u := by omega
  have len : s+w+1 = p := by omega
  have a1 : 3^(d+f)*(m+1) ≤ 2^(s+w)*(2*m+1) := by simpa using path.scale_le
  rw [eq] at a1
  rw [← len,pow_succ]
  nlinarith only [a1]

def Band (p u m : ℕ) : Prop :=
  m%2 = 1 ∧ 2^p ≤ 2*gap p u*(m+1) ∧ (3*m+1)*gap p u < u*2^p

theorem Bottom.band (h : Bottom x k m i) (a : Return p u x k l y) (lo : 3^u < 2^p) :
    Band p u m := by
  obtain ⟨j,lt,prev,next⟩ := h.previous a
  have e := a.lap.half lt prev next
  have g : gap p u + 3^u = 2^p := Nat.sub_add_cancel lo.le
  exact ⟨h.odd (by have := a.odd; omega),by nlinarith only [e,g],
    a.charge lo (fun j hj => h.least j hj.le)⟩

theorem Band.lower (h : Band p u m) (near : Near (2*x+1) p u) : x < m := by
  have up : 3*(2*x+1)*gap p u ≤ 3^u := by
    have g : gap p u + 3^u = 2^p := Nat.sub_add_cancel near.1.le
    have z := near.2
    rw [← g] at z
    nlinarith only [z]
  have lo := h.2.1
  have pg := Nat.sub_pos_of_lt near.1
  change 0 < gap p u at pg
  by_contra! bad
  have := Nat.mul_le_mul_left (gap p u) bad
  nlinarith only [near.1,lo,up,pg,this]

def cap (p u : ℕ) := u*2^p/(3*gap p u)

theorem Band.upper (h : Band p u m) (lo : 3^u < 2^p) : m ≤ cap p u := by
  have pg : 0 < gap p u := Nat.sub_pos_of_lt lo
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  nlinarith only [h.2.2,pg]


end
end Markers
end ConjectureLab.Collatz
