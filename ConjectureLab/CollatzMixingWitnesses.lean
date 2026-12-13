module

public import ConjectureLab.CollatzMixingClock
public import ConjectureLab.CollatzArrivalClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Prescribed low bits at fixed excess odd depth

Prescribing r low bits can force r odd inputs. An additional
number depending only on K suffices with an exponent 1/(K+1).
For the partner test, the same time bound controls the number
of saved halvings needed for a whole table of residues.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

open Partners Savings

variable {r K c d k n s x : ℕ}

/-- The same time and depth work for all low blocks at once.
The excess odd count over the largest forced prefix count is fixed. -/
theorem binary (r K : ℕ) (q : ¬3 ∣ x) (hc : c < 2^r) :
    ∃ y, Path (5*r+3^(r/(K+1)+16*2^K)) (r+copies K) y x ∧ y%2^r=c := by
  obtain ⟨S,e,g⟩ := many_paths (b := 0) (k := 5*r+3^(r/(K+1)+16*2^K)) q hc
    (oddSteps_le r c) (copies_pos K) (short_cover r K) (by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos 0)
  exact ⟨y,g y hy⟩

theorem all_bits (pn : 0<n) (w : Can d k n) (K : ℕ)
    (early : r+copies K ≤ d) (room : r+3^(r/(K+1)+16*2^K) ≤ k+copies K) :
    Complete n d r := by
  intro c hc
  have l := oddSteps_le r c
  exact realize_residue pn w hc rfl (copies_pos K) ((short_cover r K).relax l)
    (by omega) (by omega)

theorem after_visit (pn : 0<n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ r K d : ℕ, A+210*(r+3^(r/(K+1)+16*2^K))+copies K ≤ d →
      Complete n d r := by
  obtain ⟨A,_,g⟩ := after_one pn reach
  refine ⟨A,?_⟩
  intro r K d h
  have pos : 0 < (3:ℕ)^(r/(K+1)+16*2^K) := by positivity
  exact all_bits pn (g d (r+3^(r/(K+1)+16*2^K)) (by omega)) K
    (by omega) (by omega)

/-- A growing digit budget. When b ≥ 16·2^K, precision
(K+1)b costs at most 3^(2b) additional shortcuts. -/
theorem growing {b : ℕ} (size : 16*2^K ≤ b) (length : r ≤ (K+1)*b)
    (depth : copies K ≤ d) :
    Positions.clock r d+copies K ≤ worst d+3^(2*b) := by
  have l : r/(K+1) ≤ b := by
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le r (K+1)).trans length) (by omega)
  exact (short_clock r depth).trans (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) (by omega)) _)

end
end Mixing
end ConjectureLab.Collatz
