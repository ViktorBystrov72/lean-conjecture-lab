module

public import ConjectureLab.CollatzMixingRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Second moments at two different ternary precisions

All values in a sample have the same low digit. The sum of
squared Fourier coefficients over one period counts pairs with
a common residue. Refining the modulus by a factor h increases
the sum by a factor of at most h.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {a r t m n h u v : ℕ} {z : ℂ} {S : Sample}

def First (S : Sample) := ∀ i ∈ S.points, S.value i ≡ 1 [MOD 3]

def Primitive (n : ℕ) (z : ℂ) := ∀ i : ℕ, z^i=1 ↔ n*3 ∣ i

theorem Primitive.order (e : Primitive n z) : z^(n*3)=1 := (e _).mpr (dvd_refl _)

theorem Primitive.norm (e : Primitive n z) (p : 0<n) : ‖z‖=1 :=
  Complex.norm_eq_one_of_pow_eq_one e.order (by omega)

theorem Primitive.lower (e : Primitive (h*n) z) (p : 0<h) :
    Primitive n (z^h) := by
  intro i
  rw [← pow_mul,e, mul_assoc h n 3,Nat.mul_dvd_mul_iff_left p]

theorem Primitive.separate (e : Primitive n z) (p : 0<n) :
    z^u=z^v ↔ u ≡ v [MOD n*3] := by
  have q : orderOf z=n*3 :=
    Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr e.order)
      ((e _).mp (pow_orderOf_eq_one _))
  have f : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n*3,by omega,e.order⟩
  rw [f.pow_eq_pow_iff_modEq,q]

theorem pair_sum (e : Primitive n z) (p : 0<n) (q : u ≡ v [MOD 3]) :
    ∑ j ∈ range n, (z^j)^u * conj ((z^j)^v) =
      if u ≡ v [MOD n*3] then (n:ℂ) else 0 := by
  have b := e.norm p
  let x := z^u * conj (z^v)
  have w (j : ℕ) : (z^j)^u * conj ((z^j)^v) = x^j := by
    rw [pow_right_comm z j u,pow_right_comm z j v,map_pow,← mul_pow]
  have g (j : ℕ) : x^j=1 ↔ u*j ≡ v*j [MOD n*3] := by
    rw [show x=z^u*conj (z^v) by rfl,mul_pow,← map_pow,
      conjugate_test (by rw [norm_pow,norm_pow,b,one_pow,one_pow]),
      ← pow_mul,← pow_mul,e.separate p]
  have a : x=1 ↔ u ≡ v [MOD n*3] := by simpa using g 1
  simp_rw [w]
  split_ifs with l
  · simp [a.mpr l]
  apply cancel_sum _ (mt a.mp l)
  rw [g,mul_comm u n,mul_comm v n]
  exact q.mul_left' n

def energy (S : Sample) (n : ℕ) (z : ℂ) :=
  ∑ j ∈ range n, ‖transform S (z^j)‖^2

def collision (S : Sample) (n : ℕ) :=
  𝔼 i ∈ S.points, 𝔼 j ∈ S.points,
    if S.value i ≡ S.value j [MOD n*3] then (n:ℝ) else 0

theorem cast_mean {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((𝔼 i ∈ s, f i : ℝ) : ℂ) = 𝔼 i ∈ s, (f i:ℂ) := by
  simp only [expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]

theorem pairs (q : First S) (e : Primitive n z) (p : 0<n) :
    energy S n z = collision S n := by
  apply Complex.ofReal_inj.mp
  unfold energy collision transform
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow,← Complex.mul_conj',mean_conj,
    expect_mul_expect,← expect_sum_comm,cast_mean]
  apply expect_congr rfl
  intro i hi
  apply expect_congr rfl
  intro j hj
  rw [pair_sum e p ((q i hi).trans (q j hj).symm)]
  split <;> simp

theorem lift_energy (q : First S) (e : Primitive (h*n) z) (b : 0<h) (p : 0<n) :
    energy S (h*n) z ≤ (h:ℝ)*energy S n (z^h) := by
  rw [pairs q e (Nat.mul_pos b p),pairs q (e.lower b) p]
  simp only [collision,mul_expect]
  apply expect_le_expect
  intro i _
  apply expect_le_expect
  intro j _
  split_ifs with u v
  · simp
  · exact False.elim (v (u.of_dvd (by rw [mul_assoc]; exact dvd_mul_left _ _)))
  · positivity
  · simp

end
end Mixing
end ConjectureLab.Collatz
