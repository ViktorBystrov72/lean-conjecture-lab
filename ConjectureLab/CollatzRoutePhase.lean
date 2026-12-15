module

public import ConjectureLab.CollatzRouteVanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic amplitudes and change of ternary precision
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

theorem point_mul (n x h : ℕ) : point n x ^ h = point n (x*h) := by
  rw [point,point,pow_mul]

theorem point_lower (n x : ℕ) : point (n+1) x ^ 27 = point n x := by
  rw [point,point,pow_right_comm]
  congr 1
  rw [root,root,← Complex.exp_nat_mul,pow_succ]
  push_cast
  field_simp

def reduced (z : ℂ) := 𝔼 i ∈ range 27, z^(4^i/3)

theorem tone_reduced {z : ℂ} (h : ‖z‖ = 1) : tone z = ‖reduced (z^3)‖ := by
  have q : (𝔼 i ∈ range 27, z^(4^i)) = z*reduced (z^3) := by
    rw [reduced,mul_expect]
    apply expect_congr rfl
    intro i _
    have e : 4^i%3=1 := four_eq_one i
    rw [← pow_mul,← pow_succ']
    congr 1
    omega
  rw [tone,q,norm_mul,h,one_mul]

theorem periodic (e : x ≡ y [MOD 27^n]) : amplitude n x = amplitude n y := by
  have p : point n x ^ 3 = point n y ^ 3 := by
    rw [point_mul,point_mul,point,point]
    exact pow_eq_pow_of_modEq (e.mul_right' 3) (root_order _ (by positivity))
  rw [amplitude,amplitude,tone_reduced (point_norm _ _),tone_reduced (point_norm _ _),p]

def rise (w : List Bool) := width w - 160

theorem rise_balance (ne : w ≠ []) : rise w + 160 = width w := by
  have h := (width_bounds w).1
  have := List.length_pos_iff.mpr ne
  exact Nat.sub_add_cancel (by omega)

theorem rise_min (c : Bool) (w : List Bool) : 2 ≤ rise (c::w) := by
  have e := rise_balance (w := c::w) (by simp)
  rw [width] at e
  have := span_lo c
  omega

theorem rise_step (ne : w ≠ []) (c : Bool) : rise (c::w) = rise w + span c := by
  have e := rise_balance (w := c::w) (by simp)
  rw [width] at e
  have := rise_balance ne
  omega

theorem rise_even (w : List Bool) : 2 ∣ rise w := by
  have e : 2 ∣ width w := by
    rw [width_eq]
    omega
  unfold rise
  omega

def at_level (n x : ℕ) (w : List Bool) := (x*2^rise w) % 27^n

def component (n x : ℕ) (w : List Bool) := product n (at_level n x w) w

theorem at_parent (ne : w ≠ []) (c : Bool) (n x : ℕ) :
    parent (n+1) (at_level (n+1) x (c::w)) c = at_level n x w := by
  apply (parent_iff (Nat.mod_lt _ (by positivity)) _ _).mpr
  unfold at_level
  apply ((Nat.mod_modEq _ (27^(n+1))).of_dvd (pow_dvd_pow 27 (Nat.le_succ n))).trans
  rw [rise_step ne,pow_add,← mul_assoc,mul_comm _ (2^span c)]
  exact ((Nat.mod_modEq _ _).mul_left _).symm

theorem component_step (c : Bool) (w : List Bool) (n x : ℕ) :
    component (n+1) x (c::w) = amplitude (n+1) (x*2^rise (c::w)) * component n x w := by
  unfold component
  have e : amplitude (n+1) (at_level (n+1) x (c::w)) = amplitude (n+1) (x*2^rise (c::w)) :=
    periodic (Nat.mod_modEq _ _)
  rw [product,Nat.succ_sub_one,e]
  by_cases h : w = []
  · subst w
    rw [product,product]
  rw [at_parent h]

end
end ConjectureLab.Collatz.Route
