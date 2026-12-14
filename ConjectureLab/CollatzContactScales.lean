module

public import ConjectureLab.CollatzContactSimple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Power savings for the distance between source and depth
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem twenty (n : ℕ) : (2:ℝ)^n ≤ Occupancy.scale (20*n) := by
  have b : 1 ≤ Occupancy.weight (20*n) := by
    simpa [Occupancy.weight,Occupancy.poly] using
      (Occupancy.weight_mono (Nat.zero_le (20*n)))
  have a : 2*Occupancy.damp^20 ≤ 1 := by
    rw [Occupancy.damp,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [Descent.rate_pow]
  have g := pow_le_pow_left₀ (show 0 ≤ 2*Occupancy.damp^20 by
    have := Occupancy.damp_pos; positivity) a n
  rw [mul_pow,one_pow,← pow_mul] at g
  rw [Occupancy.scale,le_div_iff₀ (pow_pos Occupancy.damp_pos _)]
  exact g.trans b

theorem Breach.window (f : Breach (B+64)) (h : Source (B+64) x)
    (m : SimpleCase x) (u : (B:ℝ)*Occupancy.envelope (20*n) ≤ 2^(21*n)) :
    B ≤ x+65+5*2^(20*n) := by
  have a := f.strip h m (20*n)
  have b := mul_le_mul_of_nonneg_right (twenty n)
    (by positivity : (0:ℝ) ≤ 2^(20*n))
  rw [← pow_add,show n+20*n=21*n by omega] at b
  have l : (B:ℝ)-x-65-4*2^(20*n) ≤ 2^(20*n) := by
    apply le_of_mul_le_mul_left _ (Occupancy.scale_pos (20*n))
    rw [mul_comm (B:ℝ)] at u
    exact a.trans (u.trans b)
  exact_mod_cast (by linarith only [l] : (B:ℝ) ≤ x+65+5*2^(20*n))

theorem small_envelope (a : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ B : ℕ, B < 2^(21*(n+a+1)) →
    (B:ℝ)*Occupancy.envelope (20*n) ≤ 2^(21*n) := by
  have l := Occupancy.envelope_summable.tendsto_atTop_zero
  obtain ⟨N,v⟩ := eventually_atTop.1 (l.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/2^(21*(a+1)))))
  refine ⟨N,fun n u B q => ?_⟩
  have g : (B:ℝ) < 2^(21*n)*2^(21*(a+1)) := by
    rw [← pow_add,show 21*n+21*(a+1)=21*(n+a+1) by omega]
    exact_mod_cast q
  have z := v (20*n) (by omega)
  apply (mul_le_mul_of_nonneg_left z.le (Nat.cast_nonneg B)).trans
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact g.le

theorem power_window (p : m ≤ 2^(20*a)) (l : 2^(21*(n+a)) ≤ B) :
    (m*2^(20*n))^21 ≤ B^20 := by
  have v := Nat.mul_le_mul_right (2^(20*n)) p
  rw [← pow_add,show 20*a+20*n=20*(n+a) by omega] at v
  apply (Nat.pow_le_pow_left v 21).trans
  rw [← pow_mul,show 20*(n+a)*21=21*(n+a)*20 by omega,pow_mul _ (21*(n+a))]
  exact Nat.pow_le_pow_left l _

theorem choose_scale (m : ℕ) : ∃ L : ℕ, ∀ B ≥ L, ∃ n : ℕ,
    4*2^(20*n) ≤ B ∧ (m*2^(20*n))^21 ≤ B^20 ∧
    (B:ℝ)*Occupancy.envelope (20*n) ≤ 2^(21*n) := by
  have p : m ≤ 2^(20*m) := by have := Nat.lt_two_pow_self (n:=20*m); omega
  obtain ⟨N,w⟩ := small_envelope m
  refine ⟨(2^21)^(N+2+m),fun B v => ?_⟩
  have l : 0 < B := (by positivity : 0 < (2^21)^(N+2+m)).trans_le v
  let r := Nat.log (2^21) B
  have u : (2^21)^r ≤ B := Nat.pow_log_le_self _ l.ne'
  have z : B < (2^21)^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have e : N+2+m ≤ r := Nat.le_log_of_pow_le (by decide) v
  obtain ⟨n,d⟩ : ∃ n, r=n+m := ⟨r-m,by omega⟩
  rw [← pow_mul,d] at u z
  refine ⟨n,?_,power_window p u,w n (by omega) B z⟩
  rw [show (4:ℕ)=2^2 by rfl,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (show 2+20*n ≤ 21*(n+m) by omega)).trans u

theorem Breach.proximity (f : Breach (B+64)) (h : Source (B+64) x)
    (c : SimpleCase x) (u : (B:ℝ)*Occupancy.envelope (20*n) ≤ 2^(21*n))
    (l : (70*m*2^(20*n))^21 ≤ B^20) : (m*(B-x))^21 ≤ B^20 := by
  have a := f.window h c u
  have q : B-x ≤ 70*2^(20*n) := by have := Nat.two_pow_pos (20*n); omega
  have z := Nat.mul_le_mul_left m q
  rw [← mul_assoc,mul_comm m 70] at z
  exact (Nat.pow_le_pow_left z 21).trans l


end
end Contacts
end ConjectureLab.Collatz
