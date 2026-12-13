module

public import ConjectureLab.CollatzMixingTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A depth threshold of order two to the k for exponent 1/k

With k ≥ 1, the required odd depth is 2^(k+2) - 2k - 4.
The bound includes a constant in the exponent independent
of the prescribed number of ternary digits and the total depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {a K d N H b : ℕ}

def copies (K : ℕ) := sites K+sites K

theorem copies_eq (K : ℕ) : copies K+2*(K+1)+4=2^(K+3) := by
  unfold copies
  rw [pow_succ 2 (K+2)]
  have := sites_eq K
  omega

theorem copies_pos (K : ℕ) : 0 < copies K := Nat.add_pos_left (sites_pos K) _

theorem energy_cover (n : sites K ≤ N) (h : sites K+K+1 ≤ H)
    (m : N+H+2^(K+2) ≤ b) (e : a+copies K ≤ (K+1)*N+1) :
    Cover a (copies K) (width K b*copies K+1) := by
  obtain ⟨U,w,g⟩ := tower K le_rfl n (by omega) m
  rw [copies,mul_add]
  exact double w (sites_pos K) (width_even K b _) g (error_bound h) e

theorem block_count (a K : ℕ) :
    a+copies K ≤ (K+1)*(a/(K+1)+sites K)+1 := by
  have h := Nat.mod_add_div a (K+1)
  have p := Nat.mod_lt a (by omega : 0 < K+1)
  cases K with
  | zero => simp [copies,sites]
  | succ k =>
    have q := Nat.le_mul_of_pos_right k (sites_pos (k+1))
    unfold copies
    rw [mul_add,add_mul (k+1) 1 (sites (k+1)),add_mul k 1 (sites (k+1)),one_mul]
    omega

theorem absorb (K b : ℕ) :
    width K b*copies K+1 ≤ 3^(b+(K+2+sites K+3)) := by
  have step (m : ℕ) : m ≤ 3^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      have p := Nat.pow_pos (n := m) (show 0 < (3:ℕ) by decide)
      rw [pow_succ]
      omega
  have q := Nat.mul_le_mul_left (3^b) (Nat.mul_le_mul (step (K+2)) (step (sites K)))
  have e := Nat.pow_pos (n := b+(K+2+sites K)) (show 0 < (3:ℕ) by decide)
  rw [← pow_add,← pow_add] at q
  unfold width copies
  rw [← add_assoc b, pow_add 3 (b+(K+2+sites K))]
  linarith only [q,e]

theorem short_cover (a K : ℕ) :
    Cover a (copies K) (3^(a/(K+1)+16*2^K)) := by
  let N := a/(K+1)+sites K
  let H := sites K+K+1
  let b := N+H+2^(K+2)
  have g := energy_cover (show sites K ≤ N from
    Nat.le_add_left _ _)
    (le_refl H) (le_refl b) (block_count a K)
  apply g.later
  apply (absorb K b).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold b N H
  have q := sites_eq K
  rw [pow_add 2 K] at q
  rw [pow_add 2 K]
  omega

/-- The overhead above the worst unrestricted time is independent
of how far beyond the threshold d lies. -/
theorem short_clock (a : ℕ) (h : copies K ≤ d) :
    Positions.clock a d+copies K ≤ worst d+3^(a/(K+1)+16*2^K) := by
  have p := copies_pos K
  have f := (clock_le (by omega : 0 < d)).mpr ((short_cover a K).splice p h)
  have l := (worst_bounds d).1
  omega

theorem fixed (a K : ℕ) :
    Positions.clock a (copies K) ≤ 3^(a/(K+1)+16*2^K) :=
  (clock_le (copies_pos K)).mpr (short_cover a K)

theorem third (a : ℕ) : Positions.clock a 22 ≤ 3^(a/3+64) := by
  exact fixed a 2

theorem fourth (a : ℕ) : Positions.clock a 52 ≤ 3^(a/4+128) := by
  exact fixed a 3

end
end Mixing
end ConjectureLab.Collatz
