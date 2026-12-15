module

public import ConjectureLab.CollatzDyadicMinContinuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allowing an arbitrary parity at the end of an optimal extension
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- z is odd. The endpoint y need not yet be odd. -/
structure Extension (d t x z k y : ℕ) : Prop where
  pos : 0 < k
  prefixRead : Read d x t z
  step : 3*z+1 = 2^k*y
  opt : Optimal (d+1) (t+k) x y

def Allowed (d v k : ℕ) : Prop :=
  ∃ t x z y, Extension d t x z k y ∧ z % 3^d = v

theorem Extension.prefixOpt (a : Extension d t x z k y) : Optimal d t x z :=
  earlier a.opt a.prefixRead a.pos a.step

theorem Extension.shift (a : Extension d t x z k y) (i : ℕ) :
    Extension d t (2^(t+k)*i+x) (3^d*(2^k*i)+z) k (3^(d+1)*i+y) := by
  have p := a.pos
  have h := translate a.prefixOpt.path (2^k*i)
  rw [← mul_assoc,← pow_add] at h
  refine ⟨p,⟨image_of_path h,?_⟩,?_,(transfer (by omega)).mpr a.opt⟩
  · rw [mul_left_comm]
    exact (odd_shift p).mpr a.prefixRead.2
  rw [pow_succ' 3]
  linarith only [a.step]

theorem Extension.down (a : Extension d t x z k y) (p : 0 < i) (l : i ≤ k) :
    Extension d t x z i (2^(k-i)*y) := by
  have e : 3*z+1 = 2^i*(2^(k-i)*y) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l,a.step]
  refine ⟨p,a.prefixRead,e,?_⟩
  have b := a.opt
  rw [show t+k=t+i+(k-i) by omega,← Nat.add_zero (d+1)] at b
  exact optimal_prefix b (a.prefixOpt.path.join (gap_path p e)) (halves _ _)

theorem Allowed.down (a : Allowed d v k) (p : 0 < i) (l : i ≤ k) : Allowed d v i := by
  obtain ⟨t,x,z,y,b,rfl⟩ := a
  exact ⟨_,_,_,_,b.down p l,rfl⟩

theorem Allowed.parity (a : Allowed d v k) (b : Prop) :
    ∃ t x z y, Extension d t x z k y ∧ z % 3^d = v ∧ (2 ∣ y ↔ b) := by
  obtain ⟨t,x,z,y,g,rfl⟩ := a
  by_cases u : 2 ∣ y ↔ b
  · exact ⟨_,_,_,_,g,rfl,u⟩
  refine ⟨_,_,_,_,g.shift 1,by rw [Nat.mul_add_mod],?_⟩
  have h := power_odd (d+1)
  rw [mul_one]
  by_cases b <;> simp_all only [iff_true,iff_false] <;> omega

end
end ConjectureLab.Collatz.DyadicMin
