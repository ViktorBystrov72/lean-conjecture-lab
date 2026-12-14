module

public import ConjectureLab.CollatzContactLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A polynomial comparison horizon, independent of the size of the residue period
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Clear (x j L : ℕ) : Prop :=
  ∀ p, 0 < p → p ≤ L → ∀ u : ℕ, (j:ℝ)/(3*x) < |LogTwoThree.diff p u|

theorem LeastMiss.guard (w : LeastMiss x) (b : oddSteps t x ≤ x)
    (a : Clear x (oddSteps t x) (max t (2*h))) : Pass t h x := by
  refine ⟨?_,fun _ _ i q _ _ => w.cheapest t i q le_rfl⟩
  intro z s i q l
  by_contra! f
  have k := w.closeness (show Path t (oddSteps t x) x (orbit shortcut t x) from
    ⟨rfl,rfl⟩) q
  have r : (oddSteps t x:ℝ)/(3*x) < log 2 := by
    have pos : (0:ℝ)<x := by exact_mod_cast w.pos
    have u : (oddSteps t x:ℝ) ≤ x := by exact_mod_cast b
    refine lt_of_le_of_lt (b := (1:ℝ)/3) ?_ (by linarith only [log_two_gt_d9])
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [u]
  obtain ⟨p,u,g,d,e⟩ := close_pair f (k.trans_lt r)
  have ns := time_bound l f.le
  exact (a p g (by omega) u).not_ge (e.trans_le k)

theorem clear_uniform (px : 0 < x) (b : 16*L^15*j < 3*x) : Clear x j L := by
  intro p g l u
  have v : (0:ℝ) < x := by exact_mod_cast px
  have c : 16*(p:ℝ)^15*j < 3*x := by
    exact_mod_cast (Nat.mul_le_mul_right j
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left l 15))).trans_lt b
  have a : (0:ℝ) < p := by exact_mod_cast g
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 16*p^15 by positivity)
  refine lt_of_lt_of_le ?_ (LogTwoThree.uniform_bound g u)
  rw [← mul_div_assoc,div_lt_one (by positivity)]
  exact c

theorem clear_finite (px : 0 < x) (l : L < 2^2049)
    (b : 256*L^3*j^2 < 9*x^2) : Clear x j L := by
  intro p g r u
  have v : (0:ℝ) < x := by exact_mod_cast px
  have c : 256*(p:ℝ)^3*j^2 < 9*x^2 := by
    exact_mod_cast (Nat.mul_le_mul_right (j^2)
      (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left r 3))).trans_lt b
  have a : (0:ℝ) < p := by exact_mod_cast g
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 256*p^3 by positivity)
  refine lt_of_lt_of_le ?_ (LogTwoThree.finite_bound g (r.trans_lt l) u)
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity),mul_pow]
  norm_num
  exact c

theorem LeastMiss.uniform (w : LeastMiss x) (l : 2*h ≤ t)
    (b : 16*t^16 < 3*x) : Pass t h x := by
  rw [show 16*t^16 = 16*t^15*t by ring] at b
  have v := oddSteps_le t x
  refine w.guard (v.trans ?_) ?_
  · rcases Nat.eq_zero_or_pos t with r|r
    · omega
    have u := Nat.le_mul_of_pos_left t (show 0 < t^15 by positivity)
    rw [mul_assoc] at b
    omega
  rw [max_eq_left l]
  exact clear_uniform w.pos ((Nat.mul_le_mul_left _ v).trans_lt b)

theorem LeastMiss.finite (w : LeastMiss x) (l : 2*h ≤ t) (u : t < 2^2049)
    (b : 256*t^5 < 9*x^2) : Pass t h x := by
  rw [show 256*t^5 = 256*t^3*t^2 by ring] at b
  have v := oddSteps_le t x
  refine w.guard (v.trans ?_) ?_
  · by_contra! r
    have pt : 0 < t := by omega
    have f := Nat.le_mul_of_pos_left (t^2) (show 0 < t^3 by positivity)
    have g := Nat.pow_le_pow_left r.le 2
    rw [mul_assoc] at b
    omega
  rw [max_eq_left l]
  exact clear_finite w.pos u ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2)).trans_lt b)

end
end Contacts
end ConjectureLab.Collatz
