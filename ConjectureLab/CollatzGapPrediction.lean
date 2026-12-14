module

public import ConjectureLab.CollatzGapRate
public import ConjectureLab.CollatzCoalescenceVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predicting one first visit from a nearby clock and a short parity count
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners Coalescence Delays ResidueBounds

variable {M d x y t b k a c s : ℕ}

theorem clock_length (h : Clock x t a) (r : 2^k ≤ x) : k ≤ t := by
  have u := r.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
    (integer_window h).1)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u

theorem clock_meeting (h : Clock x t a) (l : k ≤ t) (r : 2^k ≤ y)
    (m : Meet k x y) : Clock y t a := by
  have p : 0 < y := (Nat.two_pow_pos k).trans_le r
  have w : Meet t x y := by
    simpa only [Nat.add_sub_of_le l] using m.advance (t-k)
  have g : ReachesOne step y := (reachesOne_iff_shortcut y).2 ⟨t,w.1.symm.trans h.path.1⟩
  obtain ⟨s,c,q⟩ := exists_clock p g
  have e := le_min l (clock_length q r)
  have z : Meet (min t s) x y := by
    simpa only [Nat.add_sub_of_le e] using m.advance (min t s-k)
  obtain ⟨rfl,rfl⟩ := same_if_meet h q z
  exact q

/-- A one-sided test. The second start need not be known to converge.
Only the first k input parities of that start are used. -/
theorem Fast.predict (f : Fast M d) (h : Clock x t a) (u : a ≤ d)
    (l : k ≤ t) (r : 2^k ≤ y) (z : Nat.dist x y ≤ 2^b) (g : d^2 ≤ M*(k-b)) :
    Clock y t a ↔ oddSteps k y ≤ d := by
  refine ⟨fun q => (before_count q l).trans u,fun v => ?_⟩
  exact clock_meeting h l r (f.meet z ((before_count h l).trans u) v g)

theorem Fast.predict_next (f : Fast M d) (h : Clock x t a) (u : a ≤ d)
    (r : 2^k ≤ x) (g : d^2 ≤ M*k) :
    Arrival (x+1) (t+a) ↔ oddSteps k (x+1) ≤ d := by
  rw [adjacent_clock h]
  exact f.predict h u (clock_length h r) (r.trans (Nat.le_succ x))
    (b := 0) (by simp [Nat.dist]) (by simpa)

theorem Fast.distinct (f : Fast M d) (h : Clock x t a) (q : Clock y s c)
    (u : a ≤ d) (v : c ≤ d) (z : Nat.dist x y ≤ 2^b) (g : ¬(t=s ∧ a=c)) :
    M*(min t s-b) < d^2 :=
  f z ((before_count h (min_le_left _ _)).trans u) ((before_count q (min_le_right _ _)).trans v)
    (fun e => g (same_if_meet h q e))

theorem Fast.height (f : Fast M d) (h : Clock x t a) (q : Clock y s c)
    (u : a ≤ d) (v : c ≤ d) (r : 2^k ≤ x) (w : 2^k ≤ y)
    (z : Nat.dist x y ≤ 2^b) (g : t+a ≠ s+c) :
    M*(k-b) < d^2 := by
  have l := le_min (clock_length h r) (clock_length q w)
  exact (Nat.mul_le_mul_left M (Nat.sub_le_sub_right l b)).trans_lt
    (f.distinct h q u v z (by rintro ⟨rfl,rfl⟩; exact g rfl))

end
end ConjectureLab.Collatz.SparseGap
