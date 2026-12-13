module

public import ConjectureLab.CollatzMixedFraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Averaging functions of several depths

A function of the first i positive depths gives the same
normalized sum on every full period with at least i ternary
digits. Multiples of three always have weight zero.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def expect (n : ℕ) (f : ℕ → ℝ) := (∑ y ∈ units n, f y) / 3^n

def Reads (i : ℕ) (f : ℕ → ℝ) := ∀ x y, ¬3 ∣ x → ¬3 ∣ y → x ≡ y [MOD 3^i] → f x = f y

variable {f g : ℕ → ℝ}

theorem expect_le (n : ℕ) (h : ∀ y, f y ≤ g y) : expect n f ≤ expect n g :=
  div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (by positivity)

theorem expect_nonneg (n : ℕ) (h : ∀ y, 0 ≤ f y) : 0 ≤ expect n f :=
  div_nonneg (sum_nonneg fun y _ => h y) (by positivity)

theorem expect_add (n : ℕ) (f g : ℕ → ℝ) :
    expect n (fun y => f y + g y) = expect n f + expect n g := by
  rw [expect,expect,expect,sum_add_distrib,add_div]

theorem expect_scale (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    expect n (fun y => c*f y) = c*expect n f := by
  rw [expect,expect,← mul_sum,mul_div_assoc]

theorem expect_sum (n : ℕ) (s : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    expect n (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, expect n (F i) := by
  simp only [expect,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem lift_mem (pi : 0 < i) (a : y ∈ units i) (b : x < 3^d) :
    3^i*x+y ∈ units (d+i) := by
  obtain ⟨h,u⟩ := mem_filter.mp a
  have l := mem_range.mp h
  have v := dvd_mul_of_dvd_left (dvd_pow_self 3 pi.ne') x
  refine mem_filter.mpr ⟨mem_range.mpr ?_,by omega⟩
  have e := Nat.mul_le_mul_left (3^i) (show x+1 ≤ 3^d from b)
  rw [mul_add,mul_one,mul_comm (3^i) (3^d)] at e
  rw [pow_add]
  omega

theorem block_sum (pi : 0 < i) (d : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ units (d+i), f y =
      ∑ z ∈ units i, ∑ q ∈ range (3^d), f (3^i*q+z) := by
  rw [sum_comm (s := units i) (t := range (3^d)),← sum_product (range (3^d)) (units i) (fun p => f (3^i*p.1+p.2))]
  apply sum_nbij' (fun y => (y/3^i,y%3^i)) (fun p => 3^i*p.1+p.2)
  · intro y a
    obtain ⟨l,u⟩ := mem_filter.mp a
    refine mem_product.mpr ⟨mem_range.mpr ?_,reduce_unit pi u⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
    exact mem_range.mp l
  · intro p a
    obtain ⟨b,g⟩ := mem_product.mp a
    exact lift_mem pi g (mem_range.mp b)
  · intro y _
    exact Nat.div_add_mod _ _
  · intro p a
    have l := mem_range.mp (mem_filter.mp (mem_product.mp a).2).1
    simp only [Nat.mul_add_div (by positivity : 0 < 3^i),Nat.div_eq_of_lt l,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  · intro y _
    dsimp only
    rw [Nat.div_add_mod]

theorem Reads.sum_add (pi : 0 < i) (h : Reads i f) (d : ℕ) :
    ∑ y ∈ units (d+i), f y = 3^d * ∑ z ∈ units i, f z := by
  rw [block_sum pi, mul_sum]
  apply sum_congr rfl
  intro z a
  have e (q) (b : q ∈ range (3^d)) : f (3^i*q+z) = f z :=
    h _ _ (mem_filter.mp (lift_mem pi a (mem_range.mp b))).2
      (mem_filter.mp a).2 (Nat.mul_add_mod _ _ _)
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat]

theorem Reads.same (pi : 0 < i) (h : Reads i f) (l : i ≤ n) :
    expect n f = expect i f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [expect,expect,h.sum_add pi,pow_add]
  field_simp

theorem same_depth (l : i ≤ j) (u : ¬3 ∣ x) (v : ¬3 ∣ y) (h : x ≡ y [MOD 3^j]) :
    best x i = best y i := by
  rw [best,best,cost_congr u v (h.of_dvd (Nat.pow_dvd_pow 3 l))]

theorem slope_mean (pi : 0 < i) (l : i ≤ n) :
    expect n (fun y => best y i) = mean i :=
  Reads.same pi (fun _ _ u v h => same_depth le_rfl u v h) l

theorem slope_square (pi : 0 < i) (l : i ≤ n) :
    expect n (fun y => best y i ^ 2) = square i :=
  Reads.same pi (fun _ _ u v h => by rw [same_depth le_rfl u v h]) l

end
end MixedSlopes
end ConjectureLab.Collatz
