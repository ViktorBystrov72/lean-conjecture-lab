module

public import ConjectureLab.CollatzResidueCeiling
public import ConjectureLab.CollatzResidueReturnTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first crossing of the uncorrected power threshold
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays Peaks

theorem error_nonneg (p : 0 < x) (s : ℕ) : 0 ≤ errorTerm s x := by
  have l := slope_pos s x
  have u := log_le_log (mul_pos l (by positivity : (0:ℝ)<x))
    (slope_bound (t:=s) (x:=x) rfl)
  rw [log_mul l.ne' (by positivity)] at u
  unfold errorTerm
  linarith only [u]

theorem error_mono (p : 0 < x) : Monotone (fun s => errorTerm s x) := by
  intro i j l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  change errorTerm i x ≤ errorTerm (i+k) x
  rw [error_step]
  exact le_add_of_nonneg_right (error_nonneg (shortcut_positive p i) k)

theorem cross_floor (p : 0 < x) (v : 1 < orbit shortcut s x) (a : Crossed x s) :
    log 2 ≤ errorTerm s x := by
  have b := cross_iff_slope.mp a
  have h := log_le_log (mul_pos (slope_pos s x) (by positivity : (0:ℝ)<x)) b
  rw [log_one,log_mul (slope_pos _ _).ne' (by positivity)] at h
  have y := log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ orbit shortcut s x by exact_mod_cast v)
  unfold errorTerm
  linarith only [h,y]

theorem first_cross (c : Clock x t d) : Crossed x t ∧ ∀ s < t, ¬Crossed x s := by
  constructor
  · rw [Crossed,c.path.2]
    exact (integer_window c).1
  intro s h a
  have b := cross_floor c.pos (c.before h) a
  exact log_gap.not_ge (b.trans ((error_mono c.pos h.le).trans (first_error c)))

theorem miss_large (p : 0 < x) (m : ¬ReachesOne step x) (s : ℕ) :
    16384 ≤ orbit shortcut s x := by
  by_contra! l
  obtain ⟨j,_,e⟩ := small_hits (shortcut_positive p s) l
  exact m ((reachesOne_iff_shortcut x).mpr ⟨s+j,by rw [shortcut_orbit_add,e]⟩)

/-- Before a repeated input the test can only fire at or after the first visit. -/
theorem crossing_simple (p : 0 < x) (a : Crossed x s)
    (u : Set.InjOn (fun i => orbit shortcut i x) ↑(range s)) :
    ReachesOne step x := by
  by_contra m
  have v := miss_large p m
  have b := cross_floor p ((show 1 < 16384 by decide).trans_le (v s)) a
  have h := b.trans (high_bound (fun i _ => v i) u)
  exact log_gap.not_ge (h.trans (le_add_of_nonneg_right (log_nonneg (by norm_num))))

theorem first_cross_simple (p : 0 < x) (a : Crossed x s)
    (b : ∀ i < s, ¬Crossed x i) (u : Set.InjOn (fun i => orbit shortcut i x) ↑(range s)) :
    Clock x s (oddSteps s x) := by
  obtain ⟨t,d,c⟩ := exists_clock p (crossing_simple p a u)
  rcases lt_trichotomy s t with h|h|h
  · exact ((first_cross c).2 s h a).elim
  · subst s
    rwa [c.path.2]
  exact (b t h (first_cross c).1).elim

end
end ResidueBounds
end ConjectureLab.Collatz
