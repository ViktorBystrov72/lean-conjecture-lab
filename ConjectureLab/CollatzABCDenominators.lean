module

public import ConjectureLab.CollatzABCWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Use only the two fixed-point denominators that occur

A pair of pattern lengths p and q needs a common scale of at most
three to the power p+q. After cancellation the same bound applies
to each signed shift. This permits variable pattern lengths.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

variable {α β : ℤ}
open Sparse

def denom (x p : ℕ) : ℕ := ((3:ℤ)^oddSteps p x - 2^p).natAbs

theorem denom_pos (x : ℕ) (pp : 0 < p) : 0 < denom x p :=
  Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Markers.powers_ne pp (oddSteps p x)))

theorem denom_le (x p : ℕ) : denom x p ≤ 3^p := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 3) (oddSteps_le p x)
  have b := Nat.pow_le_pow_left (by decide : 2 ≤ 3) p
  have eq : (3:ℤ)^oddSteps p x - 2^p = ↑(3^oddSteps p x:ℕ) - ↑(2^p:ℕ) := by
    push_cast
    rfl
  rw [denom,eq]
  have bound (i j k : ℕ) (l : i ≤ k) (r : j ≤ k) : ((i:ℤ)-j).natAbs ≤ k := by
    omega
  exact bound _ _ _ a b

theorem pair_shift (x y q : ℕ) (pp : 0 < p) :
    ∃ α : ℤ, α.natAbs ≤ 3^(p+q) ∧
      ((3:ℤ)^oddSteps p x - 2^p)*α = ↑(denom x p*denom y q:ℕ) * intercept x p := by
  have d : (3:ℤ)^oddSteps p x - 2^p ∣ (↑(denom x p*denom y q:ℕ):ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    exact dvd_mul_right (denom x p) _
  obtain ⟨α,eq⟩ := dvd_mul_of_dvd_left d (intercept x p : ℤ)
  refine ⟨α,?_,eq.symm⟩
  have h := congrArg Int.natAbs eq.symm
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h
  apply Nat.le_of_mul_le_mul_left _ (denom_pos x pp)
  calc
    _ = denom x p * denom y q * intercept x p := h
    _ = denom x p * (intercept x p * denom y q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [pow_add]
      exact Nat.mul_le_mul (intercept_le x p) (denom_le y q))

theorem pair_link (e : Power x p n) (y : ℕ) (px : 0 < x) (pp : 0 < p) (pq : 0 < q)
    (diff : orbit shortcut p x ≠ x) :
    ∃ α, Link (3^(p+q)) (denom x p*denom y q*x)
      (denom x p*denom y q*orbit shortcut (p*n) x) (p*n) (oddSteps p x*n) α := by
  obtain ⟨α,c,h⟩ := pair_shift x y q pp
  have pos := Nat.mul_pos (denom_pos x pp) (denom_pos y pq)
  exact ⟨α,Nat.mul_pos pos px,Nat.mul_pos pos (shortcut_positive px _),
    Nat.mul_le_mul_right _ (oddSteps_le p x),c,moved_at pos diff h,e.translated_at h⟩

end
end ABC
end ConjectureLab.Collatz
