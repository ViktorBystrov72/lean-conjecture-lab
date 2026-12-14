module

public import ConjectureLab.CollatzDescentCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Matching the first two notions of descent

If the first slope below one fails to give a strict descent,
the start already fits in the low bits read by that time.
The same argument gives two polynomial bounds on its size.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Markers

def Stays (k x : ℕ) := ∀ i ≤ k, x ≤ orbit shortcut i x

theorem stays_of_low (h : 1 ≤ low k x) : Stays k x :=
  fun _ b => small_source rfl (h.trans (low_le b))

theorem first_loss (h : low k x < 1) :
    ∃ i ≤ k, Peaks.slope i x < 1 ∧ ∀ j < i, 1 ≤ Peaks.slope j x := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    rw [low_succ] at h
    rcases lt_or_ge (low k x) 1 with b|b
    · obtain ⟨i,a,p,e⟩ := ih b
      exact ⟨i,by omega,p,e⟩
    exact ⟨_,le_rfl,(min_lt_iff.mp h).resolve_left b.not_gt,
      fun j l => b.trans (low_le (by omega))⟩

theorem delayed (a : Peaks.slope k x < 1) (b : ∀ j < k, 1 ≤ Peaks.slope j x)
    (h : x ≤ orbit shortcut k x) :
    3^oddSteps k x < 2^k ∧ x ≤ cap k (oddSteps k x) := by
  have l : 3^oddSteps k x < 2^k := by
    rw [Peaks.slope,InverseMass.gain,div_lt_one (by positivity)] at a
    exact_mod_cast a
  have e : 3*(x:ℝ) ≤ Peaks.slope k x * (3*x + oddSteps k x) := by
    have g := correction_charge b
    rw [one_mul] at g
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [endpoint]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl g) (slope_pos _ _).le
  rw [Peaks.slope,InverseMass.gain,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at e
  have v : 3*x*2^k ≤ 3^oddSteps k x * (3*x+oddSteps k x) := by exact_mod_cast e
  have z : 0 < gap k (oddSteps k x) := Nat.sub_pos_of_lt l
  refine ⟨l,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
  have u : gap k (oddSteps k x) + 3^oddSteps k x = 2^k := Nat.sub_add_cancel l.le
  linarith only [v,Nat.mul_le_mul_left (oddSteps k x) l.le,congrArg (3*x*·) u]

theorem stays_iff_of_cap (p : ∀ i ≤ k, ∀ d : ℕ, 3^d < 2^i → cap i d < x) :
    Stays k x ↔ 1 ≤ low k x := by
  refine ⟨fun h => ?_,stays_of_low⟩
  by_contra! a
  obtain ⟨i,b,e,g⟩ := first_loss a
  have u := delayed e g (h i b)
  exact (p i b _ u.1).not_ge u.2

theorem stays_iff (h : 2^k ≤ x) : Stays k x ↔ 1 ≤ low k x :=
  stays_iff_of_cap fun _ b _ l =>
    (cap_lt l).trans_le ((Nat.pow_le_pow_right (by decide) b).trans h)

theorem polynomial_time (h : 6*k^16 < x) : Stays k x ↔ 1 ≤ low k x :=
  stays_iff_of_cap fun _ b _ l =>
    ((cap_bound l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))).trans_lt h

theorem longer_time (h : 33*k^5 < x^2) (b : k < 2^2049) :
    Stays k x ↔ 1 ≤ low k x := by
  refine stays_iff_of_cap fun i a d l => ?_
  by_contra! u
  exact h.not_ge ((Nat.pow_le_pow_left u 2).trans ((finite_cap l (a.trans_lt b)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _))))

end
end Descent
end ConjectureLab.Collatz
