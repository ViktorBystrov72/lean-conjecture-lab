module

public import ConjectureLab.CollatzIncrementHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Persistent optimal sources on escaping tails and nontrivial cycles
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def Permanent (z d : ℕ) : Prop :=
  ∃ t x, Optimal d t x z ∧ Bottom x

theorem Follows.permanent (h : Follows z b) (l : b < d) : Permanent z d := by
  obtain ⟨x,a⟩ := opt_at (show 0 < d by omega) h.unit
  exact ⟨_,x,a,h.bottom l a⟩

theorem Permanent.miss (h : Permanent z d) (m : 2 < z) : ¬ReachesOne step z := by
  rintro v
  obtain ⟨t,x,a,b⟩ := h
  have y : ReachesOne step x :=
    reachesOne_of_shortcut_meeting (show orbit shortcut t x = orbit shortcut 0 z from a.path.1) v
  have eq := odd_bottom a.odd b y
  have w := Tally.past_one (show orbit shortcut 0 x = 1 from eq) (Nat.zero_le t)
  rw [a.path.1] at w
  omega

theorem miss_follows (p : 0 < n) (m : ¬ReachesOne step n) :
    ∃ i b, 2 < orbit shortcut i n ∧ Follows (orbit shortcut i n) b := by
  have high (t : ℕ) : 2 < orbit shortcut t n :=
    lt_of_lt_of_le (by decide : 2 < 3145728) (Rounding.misses p m)
  by_cases a : InjectiveOrbit n
  · obtain ⟨t,u⟩ := unit_tail p
    obtain ⟨j,h⟩ := escape_follows u (a.tail t)
    refine ⟨t+j,oddSteps j (orbit shortcut t n),high _,?_⟩
    rw [shortcut_orbit_add]
    exact h j le_rfl
  obtain ⟨i,k,l,q⟩ := (repeated_iff_cycle n).mp a
  obtain ⟨r,N,c⟩ := top_exists (show orbit shortcut i n ∈ periodicPoints from ⟨k,l,q⟩)
    (shortcut_positive p i)
  exact ⟨i,N-1,high i,c.follows ((high i).trans_le (c.bound _ c.lap.start)) c.lap.start⟩

theorem miss_iff (p : 0 < n) : ¬ReachesOne step n ↔
    ∃ i, 2 < orbit shortcut i n ∧ ∀ᶠ d in atTop, Permanent (orbit shortcut i n) d := by
  constructor
  · intro m
    obtain ⟨i,b,h,f⟩ := miss_follows p m
    exact ⟨i,h,(eventually_gt_atTop b).mono fun _ l => f.permanent l⟩
  rintro ⟨i,h,e⟩ v
  obtain ⟨_,a⟩ := e.exists
  exact a.miss h (reachesOne_of_shortcut_meeting
    (show orbit shortcut 0 (orbit shortcut i n) = orbit shortcut i n from rfl) v)

theorem all_depths : CollatzConjecture ↔
    ∀ z > 2, ¬3 ∣ z → ∀ D, ∃ d > D, ¬Permanent z d := by
  constructor
  · exact fun c z l _ D => ⟨D+1,by omega,fun h => h.miss l (c _ (by omega))⟩
  intro a n p
  by_contra m
  obtain ⟨i,b,h,f⟩ := miss_follows p m
  obtain ⟨d,l,r⟩ := a _ h f.unit b
  exact r (f.permanent l)

end
end ConjectureLab.Collatz.Increments
