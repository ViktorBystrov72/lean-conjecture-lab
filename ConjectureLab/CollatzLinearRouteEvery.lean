module

public import ConjectureLab.CollatzLinearRouteDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomially many long blocks for every large dyadic interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {X Z C : ℕ}

/-- The constant is allowed to depend on the target. -/
def Frequent (Z C : ℕ) : Prop :=
  ∀ n X, 1 ≤ n → 2^(C*n) ≤ X →
    ∃ d t, t+d ≤ 8*X.log2 ∧ ∀ r < 2^n, ∃ S : Finset ℕ,
      X < S.card^71 ∧ Census.Apart (2^n-1) S ∧
        ∀ x ∈ S, x%2^n=r ∧ ∀ i < 2^n, X < x+i ∧ x+i < 2*X ∧ Fusion.First t d (x+i) Z

theorem large_scale (p : 1 ≤ n) (a : 2^((5*C+3+Z)*n) ≤ X) (v : X < 2^(5*k+8)*Z) : C*n ≤ k := by
  have r : 2^(5*(C*n)+3)*Z ≤ X := by
    apply le_trans _ a
    have g : 5*(C*n)+3+Z ≤ (5*C+3+Z)*n := by
      rw [add_mul,add_mul,mul_assoc]
      have := Nat.le_mul_of_pos_right Z p
      omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide) g)
    rw [pow_add _ _ Z]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have w : 5*(C*n)+3 < 5*k+8 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right (r.trans_lt v))
  omega

theorem every (u : ¬3 ∣ Z) : ∃ C, 1 ≤ C ∧ Frequent Z C := by
  obtain ⟨C,c,h⟩ := dyadic
  let A := C+14*(Z+80)
  refine ⟨5*A+3+Z,by omega,?_⟩
  intro n X p a
  have z : 0 < Z := by omega
  have w : 8*Z ≤ X := by
    have t : 3+Z ≤ (5*A+3+Z)*n :=
      (by omega : 3+Z ≤ 5*A+3+Z).trans (Nat.le_mul_of_pos_right _ p)
    apply le_trans _ ((Nat.pow_le_pow_right (by decide : 0 < 2) t).trans a)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  obtain ⟨k,l,v⟩ := scales z w
  have b := large_scale p a v
  have m := (Nat.le_mul_of_pos_right A p).trans b
  have s : C*n ≤ k := (Nat.mul_le_mul_right n (by unfold A; omega : C ≤ A)).trans b
  obtain ⟨d,t,_,_,g,f⟩ := h n k X Z p s u l v
  have e : 5*k+3 ≤ X.log2 := le_of_not_gt fun r =>
    ((Nat.log2_lt (by omega)).mp r).not_ge ((Nat.le_mul_of_pos_right _ z).trans l)
  refine ⟨d,t,by omega,fun r hr => ?_⟩
  obtain ⟨S,j,o,i⟩ := f r hr
  refine ⟨S,?_,o,i⟩
  have q : 5*k+8+Z ≤ k/14*71 := by unfold A at m; omega
  calc
    X < 2^(5*k+8)*Z := v
    _ ≤ 2^(5*k+8+Z) := by rw [pow_add _ _ Z]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 2^(k/14*71) := Nat.pow_le_pow_right (by decide) q
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left j _

end
end ConjectureLab.Collatz.LinearRoute
