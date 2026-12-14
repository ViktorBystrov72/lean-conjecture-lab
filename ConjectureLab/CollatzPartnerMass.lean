module

public import ConjectureLab.CollatzRightmost
import Mathlib.Tactic.Linarith

/-!
# Many starts near the affine upper bound

Dilation of an extremal start leaves room for independent changes
during the first few odd inputs. All the resulting starts are at
least as large as the dilated extremum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

open Cover

variable {n b d k : ℕ}

theorem rightmost_ge (d n : ℕ) : n ≤ rightmost d n := le_rightmost rfl

/-- Dilation produces many distinct starts on the upper side of
the old frontier. Only the first b odd inputs need to be changed. -/
theorem spread (pos : 0 < n) (count : b ≤ d) (budget : 6*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S,
      orbit grow d (2^k*n) = orbit grow d y ∧ 2^k*rightmost d n ≤ y := by
  let z := rightmost d n
  have zp : 0 < z := pos.trans_le (rightmost_ge d n)
  obtain ⟨S,card,h⟩ := grow_many zp b (le_refl b) (by omega : 4*b+2*b ≤ k)
  refine ⟨S,card,fun y hy => ?_⟩
  obtain ⟨eq,head⟩ := h y hy
  constructor
  · calc
      _ = orbit grow d (2^k*z) := by rw [grow_scale,grow_scale d k z]; simp [z,rightmost_eq]
      _ = _ := by
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le count
        rw [grow_add,grow_add b r y,eq]
  · rw [mul_comm,← Nat.le_div_iff_mul_le (Nat.two_pow_pos k),head,
      Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
    exact grow_lower z b

/-- The affine error at any depth is uniform in the undilated start.
The price for 2^b witnesses is a factor 2^(6b) in the error. -/
theorem spread_error (pos : 0 < n) (count : b ≤ d) (budget : 6*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S,
      orbit grow d (2^k*n) = orbit grow d y ∧
      2^k * orbit grow d n ≤ 3^d*y + 2*2^(clock d + 6*b) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le budget
  let m := 2^r*n
  have mp : 0 < m := Nat.mul_pos (Nat.two_pow_pos r) pos
  obtain ⟨S,card,h⟩ := spread mp count (le_refl (6*b))
  refine ⟨S,card,fun y hy => ?_⟩
  obtain ⟨eq,le⟩ := h y hy
  rw [pow_add,mul_assoc]
  refine ⟨eq,?_⟩
  have bound := (uniform_error mp d).2
  have scale : orbit grow d m = 2^r * orbit grow d n := grow_scale d r n
  rw [scale] at bound
  rw [mul_assoc,pow_add]
  linarith only [Nat.mul_le_mul_left (2^(6*b)) bound,Nat.mul_le_mul_left (3^d) le]

end Partners
end ConjectureLab.Collatz
