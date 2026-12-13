module

public import ConjectureLab.CollatzCurveGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exponent 19/39 for all sufficiently large window lengths

Under the sharp approximation hypothesis, one threshold works
for every translate and every nonnegative linear combination
of the shortcut period and its odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Periods Filter Finset

theorem Sharp.cubic (h : Sharp) :
    ∀ᶠ p : ℕ in atTop, ∀ u : ℕ, 1 ≤ (p:ℝ)^3 * |gap p u|^2 := by
  filter_upwards [h.gap_lower (by norm_num : (0:ℝ)<1/2)] with p l
  intro u
  have a := pow_le_pow_left₀ zero_le_one (l u) 2
  rw [one_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ p)] at a
  norm_num at a ⊢
  exact a

theorem obstruction_size {p H : ℕ} (pp : 0 < p) (low : (8*p)^39 < H^20) :
    p^3 ≤ H^2 := by
  have hp : 0 < H := by
    by_contra! z
    simp [show H=0 by omega] at low
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_left (by omega : p ≤ 8*p) 39).trans
    (low.le.trans (Nat.pow_le_pow_right hp (by decide)))

theorem Sharp.windows (h : Sharp) :
    ∀ᶠ H : ℕ in atTop, ∀ a b : ℕ, 0 < a+b → ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading a b i) →
      s.card^39 ≤ 203^39 * H^19 := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h.cubic
  filter_upwards [eventually_ge_atTop (2*m^15)] with H high
  intro a b coeff A s hits
  by_contra! many
  obtain ⟨p,u,pp,l,e⟩ := window_obstruction coeff s hits many
  change 8*(H:ℝ)*|gap p u| < 1 at e
  rcases lt_or_ge p m with small|big
  · have upper : (16:ℝ)*p^15 ≤ 8*H := by
      have v : 2*p^15 ≤ H := (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left small.le 15)).trans high
      have r : (2:ℝ)*p^15 ≤ H := by exact_mod_cast v
      linarith only [r]
    have lower : 1 ≤ 16*(p:ℝ)^15*|gap p u| := LogTwoThree.uniform_bound pp u
    exact e.not_ge (lower.trans (mul_le_mul_of_nonneg_right upper (abs_nonneg _)))
  have size : (p:ℝ)^3 ≤ (H:ℝ)^2 := by exact_mod_cast obstruction_size pp l
  have q := (hm p big u).trans (mul_le_mul_of_nonneg_right size (sq_nonneg _))
  rw [← mul_pow] at q
  have c : 0 ≤ (H:ℝ)*|gap p u| := by positivity
  have v : (H:ℝ)*|gap p u| < 1 := by linarith only [e]
  have lt := pow_lt_pow_left₀ v c (by decide : 2 ≠ 0)
  rw [one_pow] at lt
  exact q.not_gt lt

end
end CurveBounds
end ConjectureLab.Collatz
