module

public import ConjectureLab.CollatzSparseExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer vectors with slack in the binary exponent
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

variable {k A n t x : ℕ}

/-- Every coordinate has size at most 2^(A n) and, after removing some
power of 3, size at most 2^(t-2n). -/
structure Small (A n t x : ℕ) : Prop where
  height : x ≤ (2^n)^A
  parts : ∃ u b, x=3^u*b ∧ 0 < b ∧ b*(2^n)^2 ≤ 2^t

theorem Small.pos (a : Small A n t x) : 0 < x := by
  obtain ⟨u,b,rfl,v,_⟩ := a.parts
  exact Nat.mul_pos (by positivity) v

/-- Only the first coordinate may have primes other than 2 and 3. -/
def Box (A n t : ℕ) (v : Fin (k+1) → ℕ) : Prop :=
  (∀ i, Small A n t (v i)) ∧ ∀ i, i ≠ 0 → Smooth (v i)

theorem Box.erase {v : Fin (k+2) → ℕ} (e : Box A n t v) (j : Fin (k+2)) :
    Box A n t (v ∘ j.succAbove) :=
  ⟨fun _ => e.1 _,fun _ h => e.2 _ (j.succAbove_ne_zero h)⟩

def High (t : ℕ) (z : ℚ) := ∃ w : ℤ, z = 2^t*w

theorem Small.single (h : Small A n t x) (c : ℚ) (l : c.num.natAbs < 2^n)
    (g : High t (c*x)) : c*x = 0 := by
  by_cases z : c.num = 0
  · have w := c.num_div_den
    rw [z,Int.cast_zero,zero_div] at w
    rw [← w,zero_mul]
  obtain ⟨u,b,rfl,p,bound⟩ := h.parts
  obtain ⟨w,e⟩ := g
  have v : (2:ℤ)^t ∣ c.num*(3^u*b) := by
    refine ⟨w*c.den,?_⟩
    have r := congrArg (fun q : ℚ => q*c.den) e
    rw [mul_right_comm,c.mul_den_eq_num,mul_assoc] at r
    exact_mod_cast r
  have d := Int.natAbs_dvd_natAbs.mpr v
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at d
  have cp : Nat.Coprime (2^t) (3^u) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  rw [mul_left_comm] at d
  have le := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr z) p) (cp.dvd_of_dvd_mul_left d)
  have a := Nat.mul_lt_mul_of_pos_right l p
  rw [mul_comm (2^n) b] at a
  exact (a.not_ge ((Nat.mul_le_mul_left b (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    (bound.trans le))).elim

end
end ConjectureLab.Collatz.SparseGap
