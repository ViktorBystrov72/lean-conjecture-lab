module

public import ConjectureLab.CollatzMixingPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fourier inversion on a residue class modulo three

In a sample supported on the class 1 modulo three it is enough
to test frequencies below one third of the modulus. The zero
frequency contributes one. If each other coefficient is at most
the reciprocal of the number of frequencies, no class is missed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {S : Sample} {a n u b v : ℕ} {z : ℂ}

def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

theorem root_test (p : 0 < n) (u : ℕ) : (root n)^u = 1 ↔ n ∣ u := by
  rw [root,← Complex.exp_nat_mul]
  rw [show (u:ℂ)*(2*Real.pi*Complex.I/n)=2*Real.pi*Complex.I*u/n by ring]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff p.ne'

theorem root_order (n : ℕ) (p : 0 < n) : (root n)^n = 1 :=
  (root_test p n).mpr (dvd_refl _)

theorem orthogonal (p : 0 < n) (g : 3 ∣ u) (h : ¬ n*3 ∣ u) :
    ∑ j ∈ range n, ((root (n*3))^j)^u = 0 := by
  simp_rw [pow_right_comm (root (n*3)) _ u]
  have l := root_test (by omega : 0 < n*3)
  refine cancel_sum ?_ (mt (l u).mp h)
  rw [← pow_mul,l, mul_comm u n]
  exact Nat.mul_dvd_mul_left n g

theorem bound_sum (f : ℕ → ℂ) (p : 0 < n) (h : f 0 = 1)
    (e : ∀ i, 0 < i → i < n → ‖f i‖ ≤ 1/(n:ℝ)) :
    ∑ i ∈ range n, f i ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [sum_range_succ',h]
  have g : ‖∑ i ∈ range k, f (i+1)‖ < 1 := by
    apply (norm_sum_le _ _).trans_lt
    apply (sum_le_sum (g := fun _ => 1/((k+1:ℕ):ℝ)) (fun i hi =>
      e (i+1) (by omega) (Nat.succ_lt_succ (mem_range.mp hi)))).trans_lt
    rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
    push_cast
    rw [div_lt_one (by positivity)]
    linarith
  intro q
  rw [eq_neg_of_add_eq_zero_left q,norm_neg,norm_one] at g
  exact lt_irrefl _ g

theorem nonzero (p : 0 < n)
    (e : ∀ z : ℂ, z^(n*3)=1 → z^3 ≠ 1 → ‖transform S z‖ ≤ 1/(n:ℝ)) (b : ℕ) :
    ∑ i ∈ range n, transform S ((root (n*3))^i) * ((root (n*3))^i)^b ≠ 0 := by
  apply bound_sum _ p
  · simp only [pow_zero,one_pow,transform,expect_const S.has,one_mul]
  intro i pi li
  have g := root_order (n*3) (by omega)
  have t : ((root (n*3))^i)^(n*3) = 1 := by rw [pow_right_comm,g,one_pow]
  have v : ((root (n*3))^i)^3 ≠ 1 := by
    rw [← pow_mul,ne_eq,root_test (by omega : 0<n*3)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [norm_mul,norm_pow,Complex.norm_eq_one_of_pow_eq_one t (by omega),one_pow,mul_one]
  exact e _ t v

theorem support (p : 0 < n) (h : ∀ i ∈ S.points, S.value i ≡ 1 [MOD 3])
    (e : ∀ b : ℕ, ∑ i ∈ range n,
      transform S ((root (n*3))^i) * ((root (n*3))^i)^b ≠ 0)
    (hv : v ≡ 1 [MOD 3]) :
    ∃ i ∈ S.points, S.value i ≡ v [MOD n*3] := by
  let b := n*3-v%(n*3)
  have u : v%(n*3) < n*3 := Nat.mod_lt _ (by omega)
  have k : v+b ≡ 0 [MOD n*3] := by
    have a : v ≡ v%(n*3) [MOD n*3] := (Nat.mod_mod _ _).symm
    apply (a.add_right b).trans
    rw [show v%(n*3)+b=n*3 by unfold b; omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  by_contra! bad
  apply e b
  simp_rw [transform,expect_mul,← pow_add]
  rw [← expect_sum_comm]
  apply expect_eq_zero
  intro i hi
  have m : S.value i+b ≡ v+b [MOD 3] := ((h i hi).trans hv.symm).add_right b
  apply orthogonal p (Nat.modEq_zero_iff_dvd.mp
    (m.trans (k.of_dvd (dvd_mul_left _ _))))
  intro d
  exact bad i hi (Nat.ModEq.add_right_cancel' b ((Nat.modEq_zero_iff_dvd.mpr d).trans k.symm))

theorem inversion (p : 0 < n) (h : ∀ i ∈ S.points, S.value i ≡ 1 [MOD 3])
    (e : ∀ z : ℂ, z^(n*3)=1 → z^3 ≠ 1 → ‖transform S z‖ ≤ 1/(n:ℝ))
    (hv : v ≡ 1 [MOD 3]) :
    ∃ i ∈ S.points, S.value i ≡ v [MOD n*3] :=
  support p h (nonzero p e) hv

end
end Mixing
end ConjectureLab.Collatz
