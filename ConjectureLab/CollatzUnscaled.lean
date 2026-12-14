module

public import ConjectureLab.CollatzPreimageRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPartnerThreshold

/-!
# Unscaled partners of a start that reaches one

The faster inverse clock leaves a growing supply of unused binary
digits in the target. These digits pay for the precision and the
number of starts, without dilating the original start at all.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

open Partners

variable {n d i j a b t v : ℕ}

private theorem powers_unit (t : ℕ) : ¬3 ∣ 2^t := by
  intro h
  have := Nat.prime_three.dvd_of_dvd_pow h
  omega

private theorem from_inverse {y C : ℕ} (u : ¬3 ∣ y)
    (p : Path (clock d) d y (2^t))
    (err : 2^clock d*2^t ≤ 3^d*y+C*2^clock d)
    (eq : orbit grow d n = 2^(6*b)*(2^clock d*2^t))
    (count : b ≤ d) (accuracy : 2^j*C ≤ 2^t) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ z ∈ S,
      orbit grow d n = orbit grow d z ∧
      2^j*orbit grow d n ≤ 2^j*(3^d*z) + orbit grow d n := by
  have pos : 0 < y := by omega
  have hit : orbit grow d y = 2^clock d * 2^t := by
    have h := restore (clock d) y
    rwa [p.1,p.2] at h
  obtain ⟨S,card,h⟩ := spread pos count (le_refl (6*b))
  refine ⟨S,card,fun z hz => ?_⟩
  obtain ⟨same,large⟩ := h z hz
  rw [grow_scale,hit,← eq] at same
  have le := (Nat.mul_le_mul_left (2^(6*b)) (rightmost_ge d y)).trans large
  refine ⟨same,?_⟩
  rw [eq]
  linarith only [Nat.mul_le_mul_left (2^j * 2^(6*b)) err,
    Nat.mul_le_mul_left (2^(6*b)*2^clock d) accuracy,
    Nat.mul_le_mul_left (2^j*3^d) le]

/-- The cost of one more bit of relative accuracy is 210 odd inputs.
Each doubling of multiplicity costs 1260 odd inputs. -/
theorem unscaled_near (pos : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ d b j : ℕ, A + 1260*b + 210*j ≤ d →
      ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ z ∈ S,
        orbit grow d n = orbit grow d z ∧
        2^j*orbit grow d n ≤ 2^j*(3^d*z) + orbit grow d n := by
  obtain ⟨a,i,hit⟩ := (reaches_iff_grow pos).mp reach
  obtain ⟨D,C,_,inv⟩ := uniform_inverse
  refine ⟨D+210*(2*a+C),fun d b j hd => ?_⟩
  let t := i+2*(d-a)-6*b-clock d
  have enough : j+C ≤ t := by unfold t clock; omega
  have cost : 6*b+(clock d+t) = i+2*(d-a) := by unfold t clock; omega
  have pow : orbit grow d n = 2^(6*b)*(2^clock d*2^t) := by
    rw [← pow_add,← pow_add,cost,show d=a+(d-a) by omega,grow_add,hit,grow_powers]
    congr 2
    omega
  have accuracy : 2^j*C ≤ 2^t := by
    apply (Nat.mul_le_mul_left (2^j) (Nat.lt_two_pow_self (n := C)).le).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) enough
  obtain ⟨y,u,p,e⟩ := inv d (by omega) _ (powers_unit t)
  exact from_inverse u p e pow (by omega) accuracy

end
end Routing
end ConjectureLab.Collatz
