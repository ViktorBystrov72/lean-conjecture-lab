module

public import ConjectureLab.CollatzRouteMultiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a small sum of cubes to every residue in the first class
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

theorem three_cubes {u v w : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) (r : 0 ≤ w) :
    u*v*w ≤ u^3+v^3+w^3 := by
  have e : 0 ≤ (u+v+w)*((u-v)^2+(v-w)^2+(w-u)^2) := by positivity
  linarith only [e,show 0 ≤ u*v*w by positivity]

def cover_cost (b n : ℕ) (w : List Bool) (x : ℕ) :=
  portion b n 9 0 w x + portion b n 3 54 w x + portion b n 1 108 w x

theorem at_point (l : b+w.length=n) (ne : w ≠ []) (p : 0 < x) (q : x < 27^n) :
    ‖transform (ensemble w) (point n x)‖ ≤ cover_cost b n w x := by
  have e := spectrum b x w
  rw [l] at e
  rw [e]
  have u : b < n := by have := List.length_pos_iff.mpr ne; omega
  by_cases h : 27^b ∣ x
  · rw [unit_component l q p h,mul_zero]
    exact add_nonneg (add_nonneg (cube_nonneg _ _ _ _) (cube_nonneg _ _ _ _))
      (cube_nonneg _ _ _ _)
  rw [cover_cost,portion,portion,portion,
    cube_eq l (live u h (by decide : 9 ∣ 27) 0 w),
    cube_eq l (live u h (by decide : 3 ∣ 27) 54 w),
    cube_eq l (live u h (by decide : 1 ∣ 27) 108 w),pow_zero,mul_one,one_mul]
  exact three_cubes (product_low _ _ _) (product_low _ _ _) (product_low _ _ _)

def Full (b : ℕ) (w : List Bool) :=
  ∀ y : ℕ, y ≡ 1 [MOD 3] → ∃ i ∈ (ensemble w).points,
    (ensemble w).value i ≡ y [MOD 27^(b+w.length)*3]

theorem cost_sum (h : (∑ x ∈ range (27^n), cube b n x w) < 1/13) :
    (∑ x ∈ range (27^n), cover_cost b n w x) < 1 := by
  unfold cover_cost
  rw [sum_add_distrib,sum_add_distrib]
  apply lt_of_le_of_lt (add_le_add (add_le_add
    (portion_sum b n 0 (by decide : 0 < 9) w)
    (portion_sum b n 54 (by decide : 0 < 3) w))
    (portion_sum b n 108 (by decide : 0 < 1) w))
  push_cast
  linarith only [h]

theorem full (ne : w ≠ []) (h : (∑ x ∈ range (27^(b+w.length)),
    cube b (b+w.length) x w) < 1/13) : Full b w := by
  let n := b+w.length
  have g := cost_sum h
  intro y hy
  apply support (by positivity) (ensemble_first ne) _ hy
  have p : Primitive (27^n) (root (27^n*3)) := root_test (by positivity)
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (27:ℕ)^n ≠ 0)
  change ∀ v : ℕ, ∑ i ∈ range (27^n), transform (ensemble w) ((root (27^n*3))^i) *
    ((root (27^n*3))^i)^v ≠ 0
  rw [e] at p ⊢
  apply tail_not_zero p
  change (∑ x ∈ range (27^n), cover_cost b n w x) < 1 at g
  rw [e,sum_range_succ'] at g
  have q : 0 ≤ cover_cost b n w 0 :=
    add_nonneg (add_nonneg (cube_nonneg _ _ _ _) (cube_nonneg _ _ _ _)) (cube_nonneg _ _ _ _)
  apply lt_of_le_of_lt _ (lt_of_le_of_lt (le_add_of_nonneg_right q) g)
  apply sum_le_sum
  intro i hi
  rw [← e]
  exact at_point rfl ne (by omega) (by rw [e]; have := mem_range.mp hi; omega)

end
end ConjectureLab.Collatz.Route
