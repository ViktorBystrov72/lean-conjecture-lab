module

public import ConjectureLab.CollatzMixingPairEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Covering a complete ternary block with two independent copies

An energy bound at precision c+1 can give coverage at that
precision with twice as many positions. The excess energy has
to be small relative to the number of positions in one copy.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {U : Sample} {d t c n v a : ℕ} {z : ℂ} {x : ℝ}

def Flat (U : Sample) (c : ℕ) (x : ℝ) :=
  ∀ {z : ℂ}, Primitive (3^c) z → energy U (3^c) z ≤ 1+x

theorem tail_not_zero (e : Primitive (n+1) z)
    (q : ∑ i ∈ range n, ‖transform U (z^(i+1))‖ < 1) (b : ℕ) :
    ∑ i ∈ range (n+1), transform U (z^i) * (z^i)^b ≠ 0 := by
  rw [sum_range_succ',pow_zero,transform_one,one_pow,mul_one]
  intro h
  have g := norm_sum_le (range n) (fun i => transform U (z^(i+1)) * (z^(i+1))^b)
  rw [eq_neg_of_add_eq_zero_left h,norm_neg,norm_one] at g
  simp only [norm_mul,norm_pow,e.norm (by omega),one_pow,mul_one] at g
  exact q.not_ge g

theorem pair_nonzero (f : Words U t d) (e : Primitive (3^c) z)
    (g : Flat U c x) (u : x ≤ 1/3^(d+1)) (b : ℕ) :
    ∑ i ∈ range (3^c), transform (join U U t d) (z^i) * (z^i)^b ≠ 0 := by
  have p : energy U (3^c) z ≤ 2 := by
    have s : (1:ℝ)/3^(d+1) ≤ 1 := (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    linarith only [g e,u,s]
  have q := (g (e.shift t)).trans (add_le_add_right u 1)
  obtain ⟨n,w⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (3:ℕ)^c ≠ 0)
  rw [w] at e p q ⊢
  exact tail_not_zero e (pair_bound f.digit e p q) b

theorem double (f : Words U t d) (p : 0<d) (h : 2 ∣ t)
    (g : Flat U c x) (u : x ≤ 1/3^(d+1)) (l : a+(d+d) ≤ c+1) :
    Cover a (d+d) (t+t+1) := by
  have q := f.join f p h
  have r : Primitive (3^c) (root (3^c*3)) := root_test (by positivity)
  apply both_classes (by omega)
  intro v e
  obtain ⟨i,b,m⟩ := support (by positivity) q.digit (pair_nonzero f r g u) e
  rw [← pow_succ] at m
  exact ⟨_,q.paths i b,Nat.ModEq.of_dvd (pow_dvd_pow 3 l) m⟩

theorem block_flat (b : ℕ) :
    Flat (packet (block b) (3^b) 1) b 0 := by
  intro z e
  unfold energy
  have p := base b 0
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)), pow_zero,transform_one]
  · simp
  intro i hi h
  have v : (z^i)^3 ≠ 1 := by
    rw [← pow_mul,ne_eq,e, Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) (mem_range.mp hi)
  have w : (z^i)^(3^(b+1)) = 1 := by
    rw [pow_right_comm,pow_succ 3 b,e.order,one_pow]
  obtain ⟨a,l⟩ := rotate w v (3^b*0)
  rw [factor _ _ 0,p.zero a l,mul_zero,norm_zero]
  simp

end
end Mixing
end ConjectureLab.Collatz
