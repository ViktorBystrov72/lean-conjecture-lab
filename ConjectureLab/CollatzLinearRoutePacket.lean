module

public import ConjectureLab.CollatzLinearRouteFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discount for the first nonzero carry
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def discount : ℝ := 1/2^200
def weight : ℝ := 1/2^180
def rebate : ℝ := 1/2^20

theorem constants : 0 < discount ∧ discount < 1 ∧ 0 < weight ∧ 0 < rebate ∧ rebate ≤ 1 := by
  norm_num [discount,weight,rebate]

theorem earned (q : 1 ≤ k) : discount^k ≤ rebate*weight^k := by
  have b := pow_le_pow_of_le_one constants.2.2.2.1.le constants.2.2.2.2 q
  rw [pow_one] at b
  rw [show discount = rebate*weight by norm_num [discount,rebate,weight],mul_pow]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg constants.2.2.1.le _)

def edge (n y : ℕ) (w : List Bool) := fourier.path n y w * discount^hits n y w

theorem edge_nonneg (n y : ℕ) (w : List Bool) : 0 ≤ edge n y w :=
  mul_nonneg (fourier.bounds _ _ _).1 (pow_nonneg constants.1.le _)

theorem edge_append (n y : ℕ) (w v : List Bool) :
    edge n y (w++v) = edge n y w * edge (n-w.length) (ancestor n y w) v := by
  rw [edge,edge,edge,Kernel.path_append,hits_append,pow_add]
  ring

def packet (n j h : ℕ) (F : ℕ → ℝ) (w : List Bool) (y : ℕ) :=
  if trail (digits n y w) = j then
    gain^h * (edge n y w * F (ancestor n y w)) else 0

def chargeFor (n h : ℕ) (F : ℕ → ℝ) (v : List Bool) (j : ℕ) (u : List Bool)
    (x : ℕ) (e : List ℤ) :=
  gain^h * (cost n x h v e j u * (rebate * weight^marks e) * F x)

variable {F : ℕ → ℝ}

theorem chargeFor_pos (q : 0 ≤ F x) (n h : ℕ) (v : List Bool) (j : ℕ) (u : List Bool)
    (e : List ℤ) : 0 ≤ chargeFor n h F v j u x e :=
  mul_nonneg (pow_nonneg gain_pos.le _) (mul_nonneg (mul_nonneg (cost_nonneg _ _ _ _ _ _ _)
    (mul_nonneg constants.2.2.2.1.le (pow_nonneg constants.2.2.1.le _))) q)

theorem packet_factor (l : v.length = h) (k : u.length = j) (p : j < 2^h) (hl : 4 ≤ h)
    (g : trail (digits (n+j+h) y (v++u)) = j)
    (q : 0 ≤ F (ancestor (n+j+h) y (v++u))) :
    packet (n+j+h) j h F (v++u) y ≤ chargeFor n h F v j u
      (ancestor (n+j+h) y (v++u)) (digits (n+j+h) y v) := by
  obtain ⟨d,r⟩ := unpack k g
  have s := trail_marks (by rw [digits_length]; omega) r
  unfold packet chargeFor edge hits
  rw [ite_eq_left g,d,marks_add,marks_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (factor l k p hl g) (earned s) (pow_nonneg constants.1.le _)
      (cost_nonneg _ _ _ _ _ _ _)) q) (pow_nonneg gain_pos.le _)

end
end ConjectureLab.Collatz.LinearRoute
