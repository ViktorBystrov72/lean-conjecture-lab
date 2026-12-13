module

public import ConjectureLab.CollatzMixingLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Accumulating precision at geometrically increasing odd depths

One power gives the first N ternary digits. From jN to (j+1)N
digits, a further 2^(j+1)-1 powers pay for all new frequencies
in the second moment. All layers have the same time allowance
per odd input.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {N H K b j s t d : ℕ} {U : Sample}

def extra (j : ℕ) := 2^(j+2)-1

def sites : ℕ → ℕ
  | 0 => 1
  | j+1 => sites j+extra j

theorem extra_pos (j : ℕ) : 0 < extra j := by
  unfold extra
  have := Nat.two_pow_pos (j+1)
  rw [pow_succ 2 (j+1)]
  omega

theorem extra_eq (j : ℕ) : 2*extra j = loss (j+2) := by
  unfold extra loss
  have := extra_pos j
  unfold extra at this
  rw [pow_succ 2 (j+2)]
  omega

theorem sites_eq (j : ℕ) : sites j+j+3=2^(j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [sites,show j+1+2=j+2+1 by omega,pow_succ 2 (j+2)]
    unfold extra
    omega

theorem sites_pos (j : ℕ) : 0 < sites j := by
  induction j with
  | zero => decide
  | succ j ih => rw [sites]; omega

theorem sites_le (h : j ≤ K) : sites j ≤ sites K := by
  induction K, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [sites]; omega

theorem Words.later (f : Words U t d) (h : t ≤ s) : Words U s d :=
  ⟨fun i hi => (f.paths i hi).later h,f.digit⟩

def width (K b : ℕ) := 2*((K+2)*3^b)

theorem width_even (K b d : ℕ) : 2 ∣ width K b * d :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem tower (k : ℕ) (p : k ≤ K) (n : sites K ≤ N)
    (h : K < H) (m : N+H+2^(K+2) ≤ b) :
    ∃ U, Words U (width K b * sites k) (sites k) ∧
      Flat U ((k+1)*N) (error H k) := by
  have size : N+H ≤ b := (Nat.le_add_right _ _).trans m
  induction k with
  | zero =>
    have q := packet_words (base N 0) (by decide : 0 < 1)
    refine ⟨_,q.later ?_,?_⟩
    · rw [sites,mul_one,mul_one,width]
      have u := Nat.pow_le_pow_right (by decide : 0 < 3) (show N ≤ b by omega)
      have v := Nat.le_mul_of_pos_left (3^b) (by omega : 0<K+2)
      omega
    · intro z zc
      simp only [zero_add,one_mul] at zc
      simpa only [zero_add,one_mul,error,Nat.cast_zero,mul_zero,zero_div] using block_flat N zc
  | succ j ih =>
    obtain ⟨U,f,g⟩ := ih (by omega)
    have t := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+2+1 ≤ K+2)
    obtain ⟨u,c,S,l,v,w⟩ := choose_sample (by omega : 0<j+2)
      (by omega : N+H+2^(j+2+1) ≤ b)
    rw [← extra_eq] at v
    have a : sites j ≤ (j+1)*N :=
      ((sites_le (by omega : j ≤ K)).trans n).trans (Nat.le_mul_of_pos_left N (by omega))
    have e : N+(j+1)*N=(j+2)*N := by ring
    have y : Flat (join (packet S ((j+2+1)*3^b) (extra j)) U (width K b * extra j)
        (sites j)) (N+(j+1)*N) (error H (j+1)) :=
      add_layer w f.digit g (by omega : j < H) (by omega : 0<b) a (by rw [e]; exact l)
        v (width K b * extra j)
    have r := packet_words w (extra_pos j)
    have g' : 2*((j+2+1)*3^b*extra j) ≤ width K b * extra j := by
      rw [width,← mul_assoc]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    have both := (r.later g').join f (sites_pos j) (width_even K b _)
    rw [← mul_add,add_comm (extra j)] at both
    rw [e] at y
    exact ⟨_,both,y⟩

end
end Mixing
end ConjectureLab.Collatz
