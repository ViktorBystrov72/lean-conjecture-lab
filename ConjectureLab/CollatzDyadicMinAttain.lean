module

public import ConjectureLab.CollatzDyadicMinPrecision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An attained minimum over all depths and all binary scales
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- Every synchronized dyadic representative is at least the given start. -/
def Bottom (x : ℕ) : Prop := ∀ ⦃k y⦄, Same (2^k*x) y → 2^k*x ≤ y

/-- The minimum over all partners is attained at depth d. -/
def Attains (n d : ℕ) : Prop :=
  ∀ ⦃k y⦄, Same (2^k*n) y → 2^k*low d n ≤ 2^(3*d)*y

theorem low_same (n d : ℕ) : Same (2^(3*d)*n) (low d n) :=
  ⟨d,by rw [grow_scale,low_image]⟩

theorem attain (pn : 0 < n) : ∀ᶠ d in atTop, Attains n d := by
  filter_upwards [(local_bound pn).stable] with d h
  intro k y s
  rcases lt_or_ge y (n*2^k) with l|l
  · have a : y ∈ checked n n k d := by
      rw [h]
      exact mem_pool.mpr ⟨l,s⟩
    have e := (mem_checked.mp a).2
    rw [grow_scale] at e
    exact low_le pn e.symm
  have b : low d n ≤ 2^(3*d)*n := left_self _ _
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^k) b
    _ = 2^(3*d)*(n*2^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ l

theorem Attains.bottom (a : Attains n d) : Bottom (low d n) := by
  intro k y s
  have u := ((low_same n d).scale k).trans s
  rw [← mul_assoc,← pow_add] at u
  have b := a u
  rw [add_comm,pow_add,mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

theorem Attains.fixed (pn : 0 < n) (a : Attains n d) (j : ℕ) : low (d+j) n = 2^(3*j)*low d n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have b := a (low_same n (d+(j+1)))
    rw [mul_add 3 d,pow_add,mul_assoc] at b
    refine le_antisymm ?_ (Nat.le_of_mul_le_mul_left b (by positivity))
    have l := monotone pn (d+j)
    rw [ih,← mul_assoc,← pow_add] at l
    rwa [show d+(j+1)=d+j+1 by omega,show 3*(j+1)=3+3*j by omega]

theorem floor_exists (pn : 0 < n) :
    ∃ k x, 0 < x ∧ Same (2^k*n) x ∧ Bottom x := by
  obtain ⟨d,a⟩ := (attain pn).exists
  exact ⟨_,_,low_pos pn d,low_same n d,a.bottom⟩

end
end ConjectureLab.Collatz.DyadicMin
