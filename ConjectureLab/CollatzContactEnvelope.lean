module

public import ConjectureLab.CollatzContactWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A lower bound on the entire trajectory of a candidate

For every nonempty odd prefix its slope must beat a descending line.
This remains true beyond the budget since the line then lies below
zero. At the first visit to one it gives a lower bound on the delay.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Restricted.odd (h : Restricted x) : x%2 = 1 := by
  by_contra! e
  have p : Path 1 0 x (shortcut x) := ⟨rfl,by simp [oddSteps,show x%2=0 by omega]⟩
  exact (Nat.lt_irrefl 0) (h.longer (by omega) p (at_start _)
    (by norm_num [gain]))

theorem Restricted.envelope (h : Restricted x) (p : Path t j x y) (pj : 0 < j) :
    (x:ℝ) - j < x * gain t j := by
  rcases le_or_gt j (x+64) with b|b
  · simpa only [Nat.sub_zero,show gain 0 0 = 1 by norm_num [gain],mul_one] using
      h.shorter b p (at_start _) pj
  have l : (x:ℝ) < j := by exact_mod_cast (show x < j by omega)
  exact (sub_neg.mpr l).trans_le (mul_nonneg (Nat.cast_nonneg _) (gain_pos _ _).le)

theorem Restricted.integer (h : Restricted x) (p : Path t j x y) (pj : 0 < j) :
    2^t * x < 3^j * x + 2^t * j := by
  have l := h.envelope p pj
  rw [gain,← mul_div_assoc,lt_div_iff₀ (by positivity)] at l
  exact_mod_cast (by linarith only [l] : (2:ℝ)^t * x < 3^j * x + 2^t * j)

theorem Restricted.height (h : Restricted x) (p : Path t j x y) (pj : 0 < j) :
    x < y + j := by
  exact_mod_cast (by linarith only [h.envelope p pj,gain_bound p] : (x:ℝ) < y+j)

theorem Restricted.all_times (h : Restricted x) (pt : 0 < t) :
    x < orbit shortcut t x + oddSteps t x := by
  have a : oddSteps 1 x = 1 := by simp [oddSteps,h.odd]
  exact h.height (show Path t (oddSteps t x) x (orbit shortcut t x) from ⟨rfl,rfl⟩)
    (a.ge.trans (oddSteps_mono pt x))

theorem Restricted.delay (h : Restricted x) (p : Path t j x 1) : x ≤ j := by
  have a : 0 < t := by
    by_contra! b
    have c := p.1
    rw [show t = 0 by omega,orbit] at c
    have := h.large
    omega
  have g := h.all_times a
  rw [p.1,p.2] at g
  omega

theorem Restricted.ordinary (h : Restricted x) (p : orbit step D x = 1) :
    6^x * x ≤ 2^D := by
  obtain ⟨t,q,e⟩ := Periods.contract_to_odd (by decide : 1%2 = 1) D x p
  have l := h.delay (show Path t (oddSteps t x) x 1 from ⟨q,rfl⟩)
  have b := (shortcut_envelope t x).1
  rw [q,mul_one] at b
  apply (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 6) l)).trans
  rw [e,pow_add,show (6:ℕ) = 3*2 by decide,mul_pow,mul_right_comm]
  exact Nat.mul_le_mul_right _ b

theorem Restricted.residue (h : Restricted x) : x%4 = 3 := by
  have a := h.all_times (by decide : 0 < 2)
  have l := oddSteps_le 2 x
  have e := h.odd
  have b := h.large
  by_contra! c
  have s : shortcut x = (3*x+1)/2 := ite_eq_right (by omega)
  rw [show orbit shortcut 2 x = shortcut (shortcut x) from rfl,s,
    shortcut,ite_eq_left (by omega)] at a
  omega

end
end Contacts
end ConjectureLab.Collatz
