module

public import ConjectureLab.CollatzPositionPatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two extra odd positions sweep a block of ternary digits

Hold the weighted first moment fixed. The second moment then
sweeps a whole block after a factor of nine is removed. The lower
block can be more than twice as long as the exponent scale.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Patches
open Finset

noncomputable section

open Partners Savings
open Positions Frontier

variable {M r l c x y u v z b : ℕ}

/-- Compare with the baseline (1,18·3^l). The first moments
are exactly equal, even outside the modular calculation. -/
theorem bend (l z : ℕ) (h : z < 3^l) :
    ∃ x y, x ≤ y ∧ y ≤ 18*3^l ∧ first x y = first 1 (18*3^l) ∧
      second x y ≡ second 1 (18*3^l)+9*(4*z+30*z^2) [MOD 3^(l+2)] := by
  let N := 3^l
  let y := 18*N-9*z
  have e : y+9*z=18*N := by unfold y N; omega
  refine ⟨1+6*z,y,by unfold N at *; omega,by unfold N at *; omega,?_,?_⟩
  · unfold first N at *
    omega
  · have g : second (1+6*z) y+36*(18*N)*z =
        second 1 (18*N)+9*(4*z+30*z^2) := by
      rw [← e]
      unfold second
      ring
    have dv : 3^(l+2) ∣ 36*(18*N)*z := by
      exact ⟨72*z,by unfold N; rw [pow_add]; ring⟩
    rw [← show N=3^l from rfl,← g]
    exact Nat.ModEq.symm (by simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr dv).add_left (second (1+6*z) y))

def value (M c x y : ℕ) := 3*(1+M*c)^x+2*(1+M*c)^y

theorem compare_moments (a : first x y = first u v)
    (q : second x y ≡ second u v+b [MOD 3^(l+2)]) (h : l+2 ≤ r) (c : ℕ) :
    2*value (3^r) c x y ≡ 2*value (3^r) c u v+(3^r)^2*(c^2*b)
      [MOD (3^r)^2*3^(l+2)] := by
  let M := 3^r
  have dm : M^2*3^(l+2) ∣ M^3 := by
    rw [show M^3 = M^2*M by ring]
    exact mul_dvd_mul_left _ (Nat.pow_dvd_pow _ h)
  have g := Nat.ModEq.of_dvd dm (weighted M c x y)
  have f := Nat.ModEq.of_dvd dm (weighted M c u v)
  rw [a] at g
  unfold value
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl ((M*c)^2*first u v))
  apply g.trans
  have e := (((((q.mul_left c).mul_left' M).add_left (2*first u v)).mul_left c).mul_left' M).add_left 10
  rw [← mul_assoc,← sq] at e
  apply e.trans
  convert (f.symm.add_right (M^2*(c^2*b))) using 1 <;> unfold M <;> ring

theorem high_block (h : l+2 ≤ r) (hc : ¬3 ∣ c) (z : ℕ) :
    ∃ x y, x ≤ y ∧ y ≤ 18*3^l ∧
      value (3^r) c x y ≡ value (3^r) c 1 (18*3^l)+3^(2*r+2)*z
        [MOD 3^(2*r+2+l)] := by
  obtain ⟨v,_,e⟩ := Routing.mod_solve l (c^2) 0
    (((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_right 2).pow_left l) (2*z)
  rw [zero_add] at e
  obtain ⟨i,p,q⟩ := quadratic l (by decide : ¬3 ∣ 4) (by decide : 3 ∣ 30) v
  obtain ⟨x,y,lt,b,a,w⟩ := bend l i p
  refine ⟨x,y,lt,b,?_⟩
  apply Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_left (2*r+2+l))
  have g := compare_moments a w h c
  rw [← pow_mul,← pow_add,mul_comm r 2,show 2*r+(l+2)=2*r+2+l by omega] at g
  apply g.trans
  have s := ((((q.mul_left (c^2)).trans e).mul_left' (3^(2*r+2)))).add_left
    (2*value (3^r) c 1 (18*3^l))
  rw [← pow_add] at s
  convert s using 1 <;> ring

end
end Patches
end ConjectureLab.Collatz
