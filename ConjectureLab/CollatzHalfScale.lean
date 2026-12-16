module

public import ConjectureLab.CollatzHalfBlocks
public import ConjectureLab.CollatzHeightCeiling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Whole bits on an odd cycle

Write the number of halvings as 2F+1. The single logarithmic comparison
2^F < 3^n suffices to enclose every half-lap ratio between consecutive
powers of two. Bounds for shorter prefixes use only 2^19 ≤ 3^12.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

open Real

variable {Y T : ℕ → ℕ} {i j a b n F : ℕ}

/-- Parameters are kept symbolic so no huge natural power is evaluated. -/
structure Circuit (Y T : ℕ → ℕ) (n F : ℕ) : Prop extends Run Y T where
  length : n = 68764022656
  half : F = 108988397308
  high : ∀ i, 2^71 ≤ orbit step i (Y 0)
  values : ∀ i, Y (i+n+n) = Y i
  times : ∀ i, T (i+n+n) = T i+(F+F+1)

theorem circuit_of_return (r : Run Y T) (h : ∀ i, 2^71 ≤ orbit step i (Y 0))
    (e : orbit step 355504839929 (Y 0) = Y 0)
    (hn : n = 68764022656) (hf : F = 108988397308) : Circuit Y T n F := by
  have high : High (2^71) (Y 0) 355504839929 := fun i _ => h i
  have c := high.long_counts e
  have loop (i : ℕ) : Y (i+n+n) = Y i ∧ T (i+n+n) = T i+(F+F+1) := by
    obtain ⟨y,t⟩ := r.follow i
    obtain ⟨v,u⟩ := r.follow (i+n+n)
    have w : orbit step (355504839929+(T i+i)) (Y 0) = Y i := by rw [travel,e,y]
    have g : (counts (355504839929+(T i+i)) (Y 0)).2 = i+n+n := by
      rw [counts_join,c,e,t]
      dsimp only
      omega
    have z : T (i+n+n)+(i+n+n) = 355504839929+(T i+i) := by
      apply odd_count_injective (by rw [v,r.odd]) (by rw [w,r.odd])
      rw [u,g]
    rw [z] at v
    exact ⟨v.symm.trans w,by omega⟩
  exact ⟨r,hn,hf,h,fun i => (loop i).1,fun i => (loop i).2⟩

theorem exponent_lt {m k : ℕ} (l : (2:ℕ)^m < 2^k) : m < k :=
  lt_of_not_ge fun h => l.not_ge (Nat.pow_le_pow_right (by decide) h)

theorem scale_growth (r : Run Y T) (i a : ℕ) :
    12*Nat.log 2 (Y i) + 19*a ≤ 12*(clock T i a + Nat.log 2 (Y (i+a))) + 11 := by
  have u : 2^(19*a) ≤ (3^a)^12 := by
    rw [pow_mul,← pow_mul 3,Nat.mul_comm a 12,pow_mul 3]
    exact Nat.pow_le_pow_left (by decide) _
  have l : (2:ℕ)^(12*Nat.log 2 (Y i) + 19*a) <
      2^(12*(clock T i a + Nat.log 2 (Y (i+a)) + 1)) := by
    rw [pow_add,pow_mul',pow_mul' 2 12 (clock T i a + Nat.log 2 (Y (i+a)) + 1)]
    have d := Nat.pow_le_pow_left (Nat.pow_log_le_self 2
      (by have := r.odd i; omega : Y i ≠ 0)) 12
    apply (Nat.mul_le_mul d u).trans_lt
    rw [← mul_pow,Nat.mul_comm (Y i),Nat.add_assoc,pow_add 2 (clock T i a)]
    apply Nat.pow_lt_pow_left _ (by decide)
    exact (expansion r _ _).trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide) _) (Nat.two_pow_pos _))
  have := exponent_lt l
  omega

namespace Circuit

variable (c : Circuit Y T n F)
include c

theorem positive (i : ℕ) : 0 < Y i := by have := c.odd i; omega

theorem power : 2^F < 3^n := by
  have l : (F:ℝ)*log 2 < n*log 3 := by
    have h := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).2
    rw [c.half,c.length]
    unfold Periods.gap at h
    push_cast at h ⊢
    linarith only [h,log_two_gt_d9]
  by_contra! e
  have g := log_le_log (by positivity : (0:ℝ) < ↑(3^n : ℕ)) (Nat.cast_le.mpr e)
  push_cast at g
  rw [log_pow,log_pow] at g
  exact l.not_ge g

theorem clock_period (i a : ℕ) : clock T (i+n+n) a = clock T i a := by
  unfold clock
  rw [show i+n+n+a = i+a+n+n by omega,c.times,c.times]
  omega

theorem total (i : ℕ) : clock T i (n+n) = F+F+1 := by
  rw [clock,← Nat.add_assoc,c.times,Nat.add_sub_cancel_left]

theorem half_sum (i : ℕ) : clock T i n + clock T (i+n) n = F+F+1 :=
  (clock_add c.toRun i n n).symm.trans (c.total i)

theorem lower (i : ℕ) : 2^F * Y i < 2^clock T i n * Y (i+n) :=
  (Nat.mul_lt_mul_of_pos_right c.power (c.positive i)).trans_le (expansion c.toRun _ _)

theorem upper (i : ℕ) : 2^clock T i n * Y (i+n) < 2^(F+1)*Y i := by
  have a := c.lower (i+n)
  rw [c.values] at a
  have b := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos (clock T i n))
  rw [← mul_assoc,← mul_assoc _ (2^clock T (i+n) n),← pow_add,← pow_add,c.half_sum] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=2^F)
  rw [← mul_assoc,← mul_assoc _ (2^(F+1)),← pow_add,← pow_add,
    Nat.add_comm F (clock T i n),← Nat.add_assoc]
  exact b

theorem half_bits (i : ℕ) :
    clock T i n + Nat.log 2 (Y (i+n)) ≤ F + Nat.log 2 (Y i) + 1 := by
  have t : 2^(clock T i n + Nat.log 2 (Y (i+n))) < 2^((F+1)+(Nat.log 2 (Y i)+1)) := by
    rw [pow_add,pow_add 2 (F+1)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (c.positive _).ne')).trans_lt
      ((c.upper i).trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _)
        (Nat.two_pow_pos _)))
  have := exponent_lt t
  omega

theorem complementary (i a : ℕ) (l : a ≤ n+n) :
    12*(clock T i a + Nat.log 2 (Y (i+a))) + 19*(n+n) ≤
      12*(F+F+1 + Nat.log 2 (Y i)) + 19*a + 11 := by
  have h := scale_growth c.toRun (i+a) (n+n-a)
  rw [show i+a+(n+n-a) = i+n+n by omega,c.values] at h
  have t := clock_add c.toRun i a (n+n-a)
  rw [Nat.add_sub_of_le l,c.total] at t
  omega

end Circuit
end ConjectureLab.Collatz.Returns.Half
