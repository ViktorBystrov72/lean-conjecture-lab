module

public import ConjectureLab.CollatzContactBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A necessary finite-prefix condition for a counterexample

The distinguished source need not itself be a counterexample.
Only that source has a prescribed budget. Competitors can use
arbitrarily many odd inputs.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- The alternatives that must be absent at the distinguished source. -/
structure Restricted (x : ℕ) : Prop where
  large : 64 < x
  longer : ∀ {j t i s y z}, j ≤ x+64 → Path t j x y → Path s i z y →
    gain t j < gain s i → i < j
  tie : ∀ {j t i s y z}, j ≤ x+64 → Path t j x y → Path s i z y →
    gain s i = gain t j → x ≤ z
  shorter : ∀ {j t i s y z}, j ≤ x+64 → Path t j x y → Path s i z y → i < j →
    ((x:ℝ) - ((j-i:ℕ):ℝ)) * gain s i < x * gain t j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem initial_floor : (64:ℝ) ≤ normalized 64 := by
  have a : ∀ i : Fin 64, 0 < i.val → 3^64*64 ≤ trial 140 64 i.val := by decide +kernel
  obtain ⟨x,p,e⟩ := attained 64
  have l : 3^64*64 ≤ orbit grow 64 x := by
    rcases lt_or_ge x 64 with b|b
    · exact (a ⟨x,b⟩ p).trans (trial_le _ _ _)
    exact (Nat.mul_le_mul_left _ b).trans (grow_lower _ _)
  rw [normalized,← e,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast l

set_option maxRecDepth 8192 in
theorem small_counts : ∀ i : Fin 65, oddSteps 65 i.val ≤ 40 := by decide +kernel

theorem at_start (y : ℕ) : Path 0 0 y y := ⟨rfl,rfl⟩

theorem Breach.large (f : Breach D) (h : Source D x) : 64 < x := by
  by_contra! b
  have a := small_counts ⟨x,by omega⟩
  let j := oddSteps 65 x
  have u : j ≤ 40 := a
  have p : Path 65 j x (orbit shortcut 65 x) := ⟨rfl,rfl⟩
  have q := at_start (orbit shortcut 65 x)
  have w : (64:ℝ) ≤ normalized D :=
    initial_floor.trans (normalized_strict.monotone f.long.le)
  have l : j ≤ D := by have := f.long; omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have g : 64 * gain 65 j ≤ 24 := by
    rw [gain,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (n := 3)
      (by decide) u)).trans (by decide : 64*3^40 ≤ 24*2^65)
  rcases Nat.eq_zero_or_pos j with e|e
  · have c : gain 65 j < gain 0 0 := by norm_num [gain,e]
    exact e.not_gt (h.shorter p q c)
  have v := f.loss h p q e (by norm_num : (0:ℝ) ≤ 64) w
  rw [Nat.sub_zero,show gain 0 0 = 1 by norm_num [gain],mul_one] at v
  linarith only [v,g,show (j:ℝ) ≤ 40 by exact_mod_cast u]

theorem Breach.restricted (f : Breach D) (h : Source D x) : Restricted x := by
  have u := f.room h
  refine ⟨f.large h,?_,?_,?_⟩
  · intro j t i s y z l p q b
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ D by omega)
    exact h.shorter p q b
  · intro j t i s y z l p q b
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ D by omega)
    exact h.tie p q b
  intro j t i s y z l p q b
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ D by omega)
  exact f.loss h p q b (Nat.cast_nonneg x) h.bound

theorem failure_witness (h : ¬CollatzConjecture) : ∃ x, Restricted x := by
  obtain ⟨D,f⟩ := breach_exists (mt line_sufficient h)
  obtain ⟨x,g⟩ := source_exists D
  exact ⟨x,f.restricted g⟩

end
end Contacts
end ConjectureLab.Collatz
