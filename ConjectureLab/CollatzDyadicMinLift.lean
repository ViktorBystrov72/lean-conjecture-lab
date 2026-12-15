module

public import ConjectureLab.CollatzSpectrumDelay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large final increment for a unit inverse
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem unit_scale (u : ¬3 ∣ x) (r : ℕ) : ¬3 ∣ 2^r*x := by
  induction r with
  | zero => simpa using u
  | succ r ih => rw [pow_succ',mul_assoc]; omega

theorem lift16 (u : ¬3 ∣ z) (d : ℕ) :
    ∃ x, ¬3 ∣ x ∧ orbit grow d x = 2^(4*d)*z := by
  obtain ⟨S,h,a⟩ := inverse_tree u (b := 0) (d := d) (k := 4*d) (by omega) (by omega)
  obtain ⟨x,v⟩ := card_pos.mp (show 0 < S.card by rw [h]; decide)
  exact ⟨x,(a x v).1,image_of_path (a x v).2⟩

/-- Lift the last step separately to guarantee a large offset.
The source is again a unit, so the construction can be repeated. -/
theorem large_offset (u : ¬3 ∣ z) (d : ℕ) :
    ∃ x, ¬3 ∣ x ∧ orbit grow (d+1) x = 2^(4*(d+1))*z ∧
      3^(d+1)*x+16^d ≤ orbit grow (d+1) x := by
  obtain ⟨v,w,g⟩ := lift16 u 1
  obtain ⟨x,b,e⟩ := lift16 w d
  have p : 0 < v := by omega
  have h : orbit grow (d+1) x = 2^(4*d)*orbit grow 1 v := by
    rw [grow_add,e,grow_scale]
  refine ⟨x,b,by rw [h,g,← mul_assoc,← pow_add,mul_add],?_⟩
  have l := grow_lower x d
  rw [e] at l
  have c : 3*v+1 ≤ orbit grow 1 v := increases p 0
  rw [h,pow_succ' 3]
  have eq : 2^(4*d) = 16^d := by rw [pow_mul,show (2:ℕ)^4=16 by rfl]
  rw [eq] at l ⊢
  linarith only [l,Nat.mul_le_mul_left (16^d) c]

end
end ConjectureLab.Collatz.DyadicMin
