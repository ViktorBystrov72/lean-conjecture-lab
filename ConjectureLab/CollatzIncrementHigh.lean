module

public import ConjectureLab.CollatzIncrementFollowing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing the cycle threshold forces every later optimal continuation
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem high_forces (p : y ∈ periodicPoints) (v : ¬3 ∣ shortcut y)
    (r : 3*(shortcut y:ℝ)/7 < correction d (shortcut y)) :
    Forces y d := by
  intro x t a
  have w := a.odd
  have h : orbit shortcut t x ∈ periodicPoints := by
    by_contra g
    have f : ∀ i < t+1, orbit shortcut i x ∉ periodicPoints :=
      fun i b u => g (along u (by omega))
    have e := transient_square (show 0 < x by omega) f
    rw [a.path.1,a.path.2] at e
    have m : ((2:ℝ)^(t+1)*shortcut y)^2 < 3*((x:ℝ)*3^d)^2 := by exact_mod_cast e
    rw [correction_eq a] at r
    apply r.not_ge
    apply le_of_lt
    refine below_three_sevenths v ?_ ?_
    · rw [score]; exact sub_le_self _ (by positivity)
    rw [score,sub_sub_cancel]
    field_simp
    linarith only [m]
  exact periodic_track.2 h p (last_count a.path rfl).1

theorem high_along (u : ¬3 ∣ y) (l : 0 < d) (r : 3*(y:ℝ)/7 < correction d y)
    (q : Path i j y z) :
    3*(z:ℝ)/7 < correction (d+j) z := by
  have a := append l u q
  rw [score_gain] at a
  linarith only [a,mul_lt_mul_of_pos_left r (gain_pos i j),gain_bound q]

theorem high_extend (u : ¬3 ∣ y) (l : 0 < d) (r : 3*(y:ℝ)/7 < correction d y)
    (a : Optimal d t x y) (i : ℕ) :
    Optimal (d+oddSteps i y) (t+i) x (orbit shortcut i y) := by
  have c := (cycle_test u).mpr ⟨d,r⟩
  induction i with
  | zero => simpa [orbit,oddSteps] using a
  | succ i ih =>
    have q : Path (i+1) (oddSteps (i+1) y) y (orbit shortcut (i+1) y) := ⟨rfl,rfl⟩
    have h := high_along u l r q
    rw [shortcut_orbit_add i 1,oddSteps_add i 1,← Nat.add_assoc] at h ⊢
    rw [← Nat.add_assoc t]
    have f := high_forces ((periodic_track.iterate i).1 c)
      (unit_orbit (unit_orbit u i) 1) h
    exact f.preserve (unit_orbit u i) (by omega) ih

theorem high_bottom (u : ¬3 ∣ y) (l : 0 < d) (r : 3*(y:ℝ)/7 < correction d y)
    (a : Optimal d t x y) : Bottom x := by
  refine bottom_no_drop.mpr fun k g => ?_
  obtain ⟨i,z,p⟩ := read_exists (show 0 < y by omega) k
  have q := path_to_odd (show 0 < y by omega) p.1 p.2
  have m := high_extend u l r a i
  rw [q.1,q.2] at m
  exact (min_retain m p.2).2 (g.later (by have := a.odd; omega) (by omega))

theorem Top.follows (c : Top n p N) (m : 2 < N) (b : z ∈ vertices n p) :
    Follows z (N-1) := by
  refine ⟨c.lap.unit_three b,fun i D l => ?_⟩
  have w := c.lap.forward b i
  exact high_forces (c.lap.sub w) (c.lap.unit_three (c.lap.after w))
    (c.detect m (c.lap.after w) (by omega))

end
end ConjectureLab.Collatz.Increments
