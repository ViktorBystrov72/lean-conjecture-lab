module

public import ConjectureLab.CollatzMixingJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lifting an energy estimate by one block of digits

The frequencies divisible by the block size already occur at
the old precision. For all other frequencies the new prefix
supplies a small factor. Only the number of new digits enters
the loss from the second-moment estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {b c d a j m t h n l : ℕ} {z : ℂ} {S U : Sample}

theorem multiples (p : 0<h) (n : ℕ) :
    (range (h*n)).filter (fun i => h ∣ i) = (range n).image (fun i => h*i) := by
  ext i
  simp only [mem_filter,mem_image,mem_range]
  constructor
  · rintro ⟨q,x,rfl⟩
    exact ⟨_,(Nat.mul_lt_mul_left p).mp q,rfl⟩
  rintro ⟨x,q,rfl⟩
  exact ⟨Nat.mul_lt_mul_of_pos_left q p,dvd_mul_right _ _⟩

theorem split_sum {C : ℝ} (p : 0<h) (n : ℕ) (f g : ℕ → ℝ)
    (cg : ∀ i, 0 ≤ C*g i) (lo : ∀ i, f i ≤ g i) (hi : ∀ i, ¬h ∣ i → f i ≤ C*g i) :
    ∑ i ∈ range (h*n), f i ≤ ∑ j ∈ range n, g (h*j) + C * ∑ i ∈ range (h*n), g i := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => h ∣ i) f,multiples p,
    sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left p e),Finset.mul_sum]
  apply add_le_add (sum_le_sum (fun _ _ => lo _))
  exact (sum_le_sum (fun i hi' => hi i (mem_filter.mp hi').2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => cg i))

theorem Primitive.high (e : Primitive (h*3^a) z) (w : d ≤ a) {i : ℕ} (q : ¬h ∣ i) :
    (z^i)^(3^(d+1)) ≠ 1 := by
  intro g
  have r := lower_order g (Nat.succ_le_succ w)
  rw [← pow_mul,e,pow_succ 3 a, mul_assoc h] at r
  exact q ((Nat.mul_dvd_mul_iff_right (by positivity)).mp r)

theorem raise (w : Bound S t b c m) (q : First U) (p : 0<b)
    (depth : d ≤ a) (precision : l+a ≤ c) (s j : ℕ)
    (e : Primitive (3^(l+a)) z) :
    energy (join (packet S t j) U s d) (3^(l+a)) z ≤
      (1+((2:ℝ)/3^m)^(2*j)*3^l)*energy U (3^a) ((z^(2^s))^(3^l)) := by
  have f : z^(3^(c+1))=1 := lower_order
    (show z^(3^(l+a+1))=1 by rw [pow_succ]; exact e.order) (Nat.succ_le_succ precision)
  have eq := e.shift s
  have zn := e.norm (by positivity)
  rw [pow_add 3 l] at e eq ⊢
  have g := split_sum (C := ((2:ℝ)/3^m)^(2*j)) (by positivity : 0 < (3:ℕ)^l) (3^a)
    (fun i => ‖transform (join (packet S t j) U s d) (z^i)‖^2)
    (fun i => ‖transform U ((z^(2^s))^i)‖^2)
    (by intro i; positivity) (fun i => join_le _ _ _ _ i zn)
    (fun i h => join_high w p s j d i (by rw [pow_right_comm,f,one_pow]) (e.high depth h) U)
  apply g.trans
  rw [add_mul,one_mul,mul_assoc]
  apply add_le_add
  · unfold energy
    simp only [pow_mul (z^(2^s))]
    exact le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have v := lift_energy q eq (by positivity) (by positivity)
  push_cast at v
  exact v

end
end Mixing
end ConjectureLab.Collatz
