module

public import ConjectureLab.CollatzGapSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse prefixes followed by simultaneous halvings force a meeting
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners Coalescence

variable {A d n i s x y j : ℕ}

theorem ordered_end (g : NoGap A n) (lo : 2*A*n ≤ s) (hi : s ≤ 4*A*n)
    (e : d ≤ A*n) (a : distance d i x y ≤ 3^d) (l : level d i y < level d i x)
    (u : oddSteps (i+s) x ≤ d) (v : oddSteps (i+s) y ≤ d)
    (r : oddSteps (i+s) x ≤ oddSteps i x + A) (q : oddSteps (i+s) y ≤ oddSteps i y + A)
    (h : oddSteps (i+s) x = oddSteps (i+s+2*n) x)
    (f : oddSteps (i+s) y = oddSteps (i+s+2*n) y) :
    level d (i+s+2*n) x = level d (i+s+2*n) y := by
  obtain ⟨k,b,w,hk,hb,p,z⟩ := segment u r h
  obtain ⟨m,c,j,hm,hc,t,z'⟩ := segment v q f
  rw [distance,Nat.dist_comm,Nat.dist_eq_sub_of_le l.le] at a
  exact equal_end z z' l.le
    (g lo hi e (Nat.sub_pos_of_lt l) a hk hm p t hb hc (multiple z z' l.le))

def mass (i x y : ℕ) := oddSteps i x + oddSteps i y

theorem mono (l : i ≤ j) (x y : ℕ) : mass i x y ≤ mass j x y :=
  Nat.add_le_add (oddSteps_mono l _) (oddSteps_mono l _)

/-- If the first s steps spend at most A odd inputs in total,
the next 2n cannot consist entirely of halvings unless the paths meet. -/
theorem spend_one (g : NoGap A n) (lo : 2*A*n ≤ s) (hi : s ≤ 4*A*n)
    (e : d ≤ A*n) (a : distance d i x y ≤ 3^d)
    (u : oddSteps (i+s+2*n) x ≤ d) (v : oddSteps (i+s+2*n) y ≤ d)
    (h : ¬Meet (i+s+2*n) x y) (l : mass (i+s) x y ≤ mass i x y + A) :
    mass (i+s) x y < mass (i+s+2*n) x y := by
  by_contra! bad
  have f := oddSteps_mono (Nat.le_add_right i s) x
  have r := oddSteps_mono (Nat.le_add_right i s) y
  have j := oddSteps_mono (Nat.le_add_right (i+s) (2*n)) x
  have k := oddSteps_mono (Nat.le_add_right (i+s) (2*n)) y
  unfold mass at l bad
  apply h
  apply (level_iff u v).mp
  rcases lt_trichotomy (level d i y) (level d i x) with b|b|b
  · exact ordered_end g lo hi e a b (j.trans u) (k.trans v)
      (by omega) (by omega) (by omega) (by omega)
  · exact (earlier h (by omega : i ≤ i+s+2*n)
      ((level_iff (f.trans (j.trans u)) (r.trans (k.trans v))).mp b.symm)).elim
  rw [distance,Nat.dist_comm] at a
  exact (ordered_end g lo hi e a b (k.trans v) (j.trans u)
    (by omega) (by omega) (by omega) (by omega)).symm

end
end ConjectureLab.Collatz.SparseGap
