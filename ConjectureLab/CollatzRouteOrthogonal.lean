module

public import ConjectureLab.CollatzRouteContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact normalization over all 27 frequency lifts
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

variable {z u : ℂ}

theorem orthogonal_pair (e : Primitive 27 z) (h : ‖u‖ = 1)
    (li : i ∈ range 27) (lj : j ∈ range 27) :
    ∑ t ∈ range 27, (u*z^t)^(4^i) * conj ((u*z^t)^(4^j)) =
      if i = j then (27:ℂ) else 0 := by
  have p := pair_sum e (by decide) ((four_eq_one i).trans (four_eq_one j).symm)
  have k : 4^i ≡ 4^j [MOD 27*3] ↔ i=j := by
    constructor
    · intro a
      exact (four_inj (r := 3) a).eq_of_lt_of_lt (mem_range.mp li) (mem_range.mp lj)
    rintro rfl
    exact Nat.ModEq.refl _
  have w (t : ℕ) : (u*z^t)^(4^i)*conj ((u*z^t)^(4^j)) =
      (u^(4^i)*conj (u^(4^j)))*((z^t)^(4^i)*conj ((z^t)^(4^j))) := by
    rw [mul_pow,mul_pow,map_mul,mul_mul_mul_comm]
  simp only [w,← mul_sum,p,k,Nat.cast_ofNat]
  split
  · rename_i a
    subst j
    rw [Complex.mul_conj',norm_pow,h,one_pow,Complex.ofReal_one,one_pow,one_mul]
  rw [mul_zero]

theorem orthogonal_lifts (e : Primitive 27 z) (h : ‖u‖ = 1) :
    ∑ t ∈ range 27, tone (u*z^t)^2 = 1 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp_rw [tone,Complex.ofReal_pow,← Complex.mul_conj',mean_conj,
    expect_mul_expect,← expect_sum_comm]
  have p : (range 27).Nonempty := nonempty_range_iff.mpr (by decide)
  conv_rhs => rw [← expect_const p (1:ℂ)]
  apply expect_congr rfl
  intro i hi
  calc
    _ = (𝔼 j ∈ range 27, if i = j then (27:ℂ) else 0) :=
      expect_congr rfl (fun j hj => orthogonal_pair e h hi hj)
    _ = 1 := by
      rw [expect_eq_sum_div_card,sum_ite_eq,card_range]
      simp only [hi,↓reduceIte,Nat.cast_ofNat]
      norm_num

theorem lift_sum (n v : ℕ) :
    ∑ t ∈ range 27, amplitude (n+1) (v+27^n*t)^2 = 1 := by
  let z := root (27^(n+1)*3)
  have e : Primitive (27^n*27) z := by rw [← pow_succ]; exact root_test (by positivity)
  have h := orthogonal_lifts (e.lower (by positivity)) (point_norm (n+1) v)
  simp only [amplitude,point,pow_add,pow_mul]
  exact h

end
end ConjectureLab.Collatz.Route
