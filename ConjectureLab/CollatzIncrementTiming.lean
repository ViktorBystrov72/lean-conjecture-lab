module

public import ConjectureLab.CollatzIncrementSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two clocks determine the four possible cases
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem Pair.signed (p : Pair d t s x y z) :
    (2:ℝ)^s * increment d x + 2^s*(3*x) = 2^t*y := by
  rw [increment,mul_sub,sub_add_cancel,p.value_eq]

theorem Pair.sign (p : Pair d t s x y z) (l : 0 < d) :
    (0 < increment d x ↔ t ≠ s ∧ t ≤ s+2) ∧
    (increment d x = 0 ↔ t = s) ∧
    (increment d x < 0 ↔ s+4 ≤ t) := by
  have v : 0 < (2:ℝ)^s := by positivity
  have a : 0 < increment d x ↔ 2^s*(3*x) < 2^t*y := by
    have f : (2:ℝ)^s*(3*x) < 2^t*y ↔ 2^s*(3*x) < 2^t*y := by exact_mod_cast Iff.rfl
    rw [← f,← p.signed,← mul_pos_iff_of_pos_left v]
    constructor <;> intro h <;> linarith only [h]
  have b : increment d x = 0 ↔ 2^t*y = 2^s*(3*x) := by
    rw [← mul_eq_zero_iff_left v.ne',← add_eq_right (b:=(2:ℝ)^s*(3*x)),p.signed]
    exact_mod_cast Iff.rfl
  have c : increment d x < 0 ↔ 2^t*y < 2^s*(3*x) := by
    have f : (2:ℝ)^t*y < 2^s*(3*x) ↔ 2^t*y < 2^s*(3*x) := by exact_mod_cast Iff.rfl
    rw [← f,← p.signed,← mul_lt_mul_iff_right₀ v,mul_zero]
    constructor <;> intro h <;> linarith only [h]
  rw [a,b,c]
  have f := p.zero l
  have g := p.negative l
  have w : 2^s*(3*x) < 2^t*y → t ≤ s+2 := by
    intro e
    rcases lt_or_ge s t with h|h
    · exact (p.full h e).1
    omega
  omega

theorem Pair.cases (p : Pair d t s x y z) (l : 0 < d) :
    (t < s ∧ 0 < increment d x ∧ increment d x < 1) ∨
    (t = s ∧ y = 3*x ∧ increment d x = 0) ∨
    ((t = s+1 ∨ t = s+2) ∧ increment d x = 1) ∨
    (s+4 ≤ t ∧ 3 ∣ y ∧ increment d x < 0) := by
  obtain ⟨a,b,c⟩ := p.sign l
  have v : 0 < (2:ℝ)^s := by positivity
  have f : increment d x = 1 ↔ 2^t*y = 2^s*(3*x+1) := by
    rw [← mul_right_inj' v.ne',mul_one]
    have r : (2:ℝ)^t*y = 2^s*(3*x+1) ↔ 2^t*y = 2^s*(3*x+1) := by exact_mod_cast Iff.rfl
    rw [← r,← p.signed]
    constructor <;> intro h <;> linarith only [h]
  rcases lt_trichotomy t s with e|e|e
  · left
    refine ⟨e,a.mpr (by omega),lt_of_le_of_ne (increment_le p.longer.odd _) ?_⟩
    intro u
    have r : Read 0 (2^t*y) t y := ⟨rfl,p.shorter.odd⟩
    have := r.div_iff.mp (show 2^s ∣ 2^t*y from ⟨_,f.mp u⟩)
    omega
  · exact .inr (.inl ⟨e,(odd_pow_unique p.shorter.odd (by have := p.longer.odd; omega)
      ((p.zero l).mpr e)).2,b.mpr e⟩)
  right; right
  rcases lt_trichotomy (2^t*y) (2^s*(3*x)) with h|h|h
  · have u := p.negative l h
    exact .inr ⟨u,by_contradiction fun n => (p.unit l n).not_gt h,c.mpr u⟩
  · exact (e.ne' ((p.zero l).mp h)).elim
  have ⟨q,r⟩ := p.full e h
  exact .inl ⟨by omega,f.mpr r⟩

end
end ConjectureLab.Collatz.Increments
