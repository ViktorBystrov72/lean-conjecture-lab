module

public import ConjectureLab.CollatzContactLast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A harmonic upper bound on the increments before a first breach
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Breach.gain_floor (f : Breach (B+64)) (h : Source (B+64) x)
    (l : j < B) (p : Path t j x y) :
    (B:ℝ)-j ≤ gain t j * B := by
  rcases Nat.eq_zero_or_pos j with z|v
  · have a := f.restricted h
    have u : oddSteps 1 x=1 := by simp [oddSteps,a.odd]
    have t0 : t=0 := by
      by_contra! q
      have w := oddSteps_mono (show 1 ≤ t by omega) x
      rw [p.2] at w
      omega
    simp [t0,z,gain]
  obtain ⟨r,e⟩ : ∃ r, B+64=j+r := ⟨B+64-j,by omega⟩
  have a := f.past r (by omega)
  have b := (show normalized r ≤ gain t j * normalized (B+64) by
    rw [e] at h ⊢
    exact h.floor p)
  have c : normalized (B+64) < (B:ℝ) := by
    have := f.below
    push_cast at this
    linarith only [this]
  have g : (B:ℝ)+64 = j+r := by exact_mod_cast e
  linarith only [a,g,b,mul_lt_mul_of_pos_left c (gain_pos t j)]

theorem increment (r : Read j x t y) :
    (3*(level (j+1) x-level j x))*gain t j = 1 := by
  rw [level,level,read_step r,r.1,gain]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem Breach.price (f : Breach (B+64)) (h : Source (B+64) x)
    (l : j < B) :
    3*(level (j+1) x-level j x)*((B:ℝ)-j) ≤ B := by
  obtain ⟨t,y,r⟩ := read_exists h.pos j
  have a := f.gain_floor h l (Frontier.path_to_odd h.pos r.1 r.2)
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤
      3*(level (j+1) x-level j x) from
    mul_nonneg (by norm_num) (sub_nonneg.mpr (level_mono x (Nat.le_succ j))))
  rwa [← mul_assoc,increment r,one_mul] at b

theorem log_cut {z : ℝ} (p : 1 < z) :
    1 ≤ (log z-log (z-1))*z := by
  have e : 0 < z := by linarith only [p]
  have g := log_le_sub_one_of_pos (div_pos (sub_pos.mpr p) e)
  rw [log_div (by linarith) e.ne',le_sub_iff_add_le,le_div_iff₀ e] at g
  linarith only [g]

theorem Breach.harvest (f : Breach (B+64)) (h : Source (B+64) x)
    (l : j < B) :
    3*(level j x-x) ≤ (B:ℝ)*(log B-log (B-j:ℝ)) := by
  induction j with
  | zero => simp [level,orbit]
  | succ j ih =>
    have a := ih (by omega)
    have p : 1 < (B:ℝ)-j := by
      have z : (j:ℝ)+1 < B := by exact_mod_cast l
      linarith only [z]
    have u := mul_le_mul_of_nonneg_left (log_cut p) (Nat.cast_nonneg B)
    have w := f.price h (show j < B by omega)
    have v : 3*(level (j+1) x-level j x) ≤
        B*(log (B-j:ℝ)-log ((B:ℝ)-j-1)) := by
      apply le_of_mul_le_mul_right _ (by linarith only [p] : 0 < (B:ℝ)-j)
      rw [mul_assoc (B:ℝ)]
      exact w.trans (by simpa only [mul_one] using u)
    rw [Nat.cast_succ,← sub_sub]
    linarith only [a,v]

end
end Contacts
end ConjectureLab.Collatz
