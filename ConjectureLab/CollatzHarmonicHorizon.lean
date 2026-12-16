module

public import ConjectureLab.CollatzHarmonicSimple
public import ConjectureLab.CollatzDelayPositions
public import ConjectureLab.CollatzResidueFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One finite horizon for all targets in a hyperbolic region

A single approximation to the harmonic limit gives one cutoff
for all first visits with x*y at most X and all escape decisions
up to X. The formula for the ordinary first visit to one uses
a bounded odd count and a finite set of occupied positions.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddMass

noncomputable section

open Finset Partners InverseMass ResidueBounds Delays Positions

variable {x y t s d X k D : ℕ}

theorem floor_le (p : 0 < x) (l : x ≤ X) :
    1 / (8*X:ℝ) ≤ 1 / (4*x:ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  have m : (x:ℝ) ≤ X := by exact_mod_cast l
  linarith only [m,show (0:ℝ) ≤ x by positivity]

theorem Horizon.first (a : Horizon X k) (p : 0 < x)
    (l : x*y ≤ X) (h : First y t x) : oddSteps t x < 5*k := by
  by_contra! b
  have c := simple_error p (first_simple h)
    (show Path t (oddSteps t x) x y from ⟨h.1,rfl⟩)
  have py := (shortcut_positive p t).trans_eq h.1
  have e : x ≤ X := (Nat.le_mul_of_pos_right _ py).trans l
  have m : (x:ℝ)*y ≤ X := by exact_mod_cast l
  have n : (x:ℝ) ≤ X := by exact_mod_cast e
  apply (a.bound p b).not_ge
  exact (one_div_le_one_div_of_le (by positivity)
    (by linarith only [m,n])).trans c

theorem path_time (p : 0 < x) (l : x ≤ X) (h : Path t d x y) :
    t ≤ 2*d + Nat.log 2 X := by
  have py := (shortcut_positive p t).trans_eq h.1
  have u := l.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X)
  have b : 2^t < 2^(2*d+(Nat.log 2 X+1)) := by
    rw [pow_add,pow_mul]
    apply (Nat.le_mul_of_pos_right (2^t) py).trans_lt
    rw [← Frontier.image_of_path h]
    exact (Minima.four_bound p d).trans_lt (Nat.mul_lt_mul_of_pos_left u (by positivity))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp b
  omega

/-- First visits can be sought by integer equations over a bounded
rectangle. The finite patterns include the empty path. -/
theorem Horizon.visit_iff (a : Horizon X k) (p : 0 < x) (l : x*y ≤ X) :
    (∃ t, orbit shortcut t x = y) ↔
      ∃ d < 5*k, ∃ t ≤ 2*d + Nat.log 2 X,
        ∃ w, Pattern t d w ∧ 3^d*x+w = 2^t*y := by
  constructor
  · intro hit
    obtain ⟨i,b⟩ := Peaks.first_exists hit
    have h : Path i (oddSteps i x) x y := ⟨b.1,rfl⟩
    have py := (shortcut_positive p i).trans_eq b.1
    exact ⟨_,a.first p l b,i,path_time p ((Nat.le_mul_of_pos_right _ py).trans l) h,
      path_exact.mp h⟩
  rintro ⟨d,_,t,_,h⟩
  exact ⟨t,(path_exact.mpr h).1⟩

theorem Horizon.clock_lt (a : Horizon X k) (l : x ≤ X) (c : Clock x t d) :
    d < 5*k := by
  have g : First 1 t x := ⟨c.path.1,fun i h => (c.before h).ne'⟩
  exact c.path.2 ▸ a.first c.pos (by simpa only [mul_one] using l) g

/-- The last two positions are excluded so that no later lap at one
can witness the equation. The only variable clock is d. -/
theorem Horizon.arrival_iff (a : Horizon X k) (p : 0 < x) (l : x ≤ X) :
    Arrival x D ↔ ∃ d < 5*k, D = slot x d+d ∧
      ∃ w, Pattern (slot x d-2) d w ∧ 3^d*x+w = 2^slot x d := by
  rw [Arrival,Delays.first_iff p]
  constructor
  · rintro ⟨t,d,c,e⟩
    exact ⟨d,a.clock_lt l c,by rw [slot_time c]; exact e,
      by rw [slot_time c]; exact (clock_iff_sum p).mp c⟩
  rintro ⟨d,_,e,v⟩
  exact ⟨_,_,(clock_iff_sum p).mpr v,e⟩

theorem Horizon.simple (a : Horizon X k) (p : 0 < x) (l : x ≤ X)
    (b : 5*k ≤ oddSteps t x) (h : SimpleInputs x t) : InjectiveOrbit x := by
  apply (survival_positive_iff p).mp
  have g := (floor_le p l).trans (simple_weight p h)
  linarith only [a.bound p b,g]

theorem Horizon.escape_iff (a : Horizon X k) (p : 0 < x) (l : x ≤ X) :
    InjectiveOrbit x ↔ 1/(4*x:ℝ) ≤ weight (5*k) x := by
  refine ⟨fun h => escape_weight p h _,fun b => (survival_positive_iff p).mp ?_⟩
  linarith only [a.bound p le_rfl,(floor_le p l).trans b]

/-- A bounded start has a repetition strictly before any endpoint
at or above the chosen odd depth. -/
theorem Horizon.repeat (a : Horizon X k) (p : 0 < x) (l : x ≤ X)
    (m : ¬InjectiveOrbit x) (b : 5*k ≤ oddSteps t x) :
    ∃ i j, i < j ∧ j < t ∧ orbit shortcut i x = orbit shortcut j x := by
  by_contra n
  apply m
  apply a.simple p l b
  intro i hi j hj e
  rcases lt_trichotomy i j with r|r|r
  · exact (n ⟨i,j,r,mem_range.mp hj,e⟩).elim
  · exact r
  · exact (n ⟨j,i,r,mem_range.mp hi,e.symm⟩).elim

end

end ConjectureLab.Collatz.OddMass
