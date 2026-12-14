module

public import ConjectureLab.CollatzGapLong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A d log₂ d lower bound with asymptotic coefficient one
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Coalescence

variable {t i d k M C B : ℕ}

theorem Apart.down (p : Apart d t) (l : i ≤ t) : Apart d i := by
  obtain ⟨x,z,a,b,f⟩ := p
  exact ⟨x,z,(oddSteps_mono l _).trans a,(oddSteps_mono l _).trans b,earlier f l⟩

theorem losses (u : 2*(M+1)*C ≤ k) (v : 2*(M+1)*B ≤ d) :
    M*k*d ≤ (M+1)*((k-C)*(d-B)) := by
  have x : C ≤ k := (Nat.le_mul_of_pos_left _ (by positivity)).trans u
  have y : B ≤ d := (Nat.le_mul_of_pos_left _ (by positivity)).trans v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le x
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le y
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  linarith only [Nat.mul_le_mul_right (B+j) u,Nat.mul_le_mul_right (C+i) v,
    Nat.zero_le (M*C*B),Nat.zero_le (C*B)]

theorem parameters (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ L j : ℕ, 2 ≤ L ∧ 517*2^L+j ≤ d ∧
      M*Nat.log 2 d*d/(M+1) ≤ L*j := by
  let C := Nat.clog 2 (2*(M+1)*517)
  filter_upwards [eventually_ge_atTop (2^(2*(M+1)*C+C+2))] with d l
  have p : 0 < d := (Nat.two_pow_pos _).trans_le l
  let k := Nat.log 2 d
  have q : 2*(M+1)*C+C+2 ≤ k := (Nat.le_log_iff_pow_le (by decide) p.ne').2 l
  let B := 517*2^(k-C)
  have r : 2*(M+1)*B ≤ d := by
    calc
      _ = (2*(M+1)*517)*2^(k-C) := by unfold B; ring
      _ ≤ 2^C*2^(k-C) := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      _ = 2^k := by rw [← pow_add,Nat.add_sub_of_le (by omega : C ≤ k)]
      _ ≤ _ := Nat.pow_log_le_self _ p.ne'
  have b : B ≤ d := (Nat.le_mul_of_pos_left _ (by positivity)).trans r
  exact ⟨k-C,d-B,by omega,by change B+(d-B) ≤ d; omega,
    Nat.div_le_of_le_mul (losses (by omega : 2*(M+1)*C ≤ k) r)⟩

theorem logarithmic (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, Apart d (M*Nat.log 2 d*d/(M+1)) := by
  filter_upwards [parameters M] with d e
  obtain ⟨L,j,l,v,w⟩ := e
  exact (lower l (by omega : 505*2^L+j ≤ d)).down w

end
end ConjectureLab.Collatz.LongGap
