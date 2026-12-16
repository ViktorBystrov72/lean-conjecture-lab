module

public import ConjectureLab.CollatzDigitCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous bound for all initial intervals

The extra logarithm in the cutoff comparison is absorbed by the shorter
length. This also allows the shorter cutoff to vanish.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
noncomputable section

variable {X Y n H h m : ℕ} {L : Test}

theorem freq_bound (S : Test) (N : ℕ) : 0 ≤ freq S N ∧ freq S N ≤ 1 := by
  obtain ⟨l,r⟩ := count_range S N
  by_cases h : N=0
  · simp [freq,h]
  exact ⟨div_nonneg l (by positivity),(div_le_iff₀ (by positivity)).mpr (by rwa [one_mul])⟩

theorem main_bound (L S : Test) (m N : ℕ) :
    0 ≤ main L S m N ∧ main L S m N ≤ 1 := by
  have a : 0 ≤ slots m S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mark_nonneg _
  have b : slots m S ≤ (m:ℝ)^2 := by
    apply le_trans (b:=∑ _i ∈ range m, ∑ _j ∈ range m, (1:ℝ))
    · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mark_le _
    simp [sq]
  have l : 0 ≤ slots m S/(m:ℝ)^2 := div_nonneg a (by positivity)
  have r : slots m S/(m:ℝ)^2 ≤ 1 := by
    by_cases hm : m=0
    · simp [hm]
    rwa [div_le_iff₀ (by positivity),one_mul]
  obtain ⟨u,v⟩ := freq_bound L N
  exact ⟨mul_nonneg l u,(mul_le_mul r v u zero_le_one).trans_eq (one_mul _)⟩

theorem allowance_rate (hm : 0 < m) (hh : 0 < H) (n h : ℕ) :
    4*rate h ≤ allowance m n H h := by
  have v : (4:ℝ) ≤ 10*m*H := by
    have a : 1 ≤ m*H := Nat.mul_pos hm hh
    have b : 4 ≤ 10*(m*H) := by omega
    rw [mul_assoc]
    exact_mod_cast b
  exact (mul_le_mul_of_nonneg_right v (rate_pos _).le).trans
    (le_add_of_nonneg_left (by positivity))

private theorem absorb (y : 0 < Y) (p : Y ≤ X)
    (hm : 0 < m) (hh : 0 < H) (n h : ℕ) :
    Y*cost m n H h X Y ≤ X*allowance m n H h := by
  have b : (Y:ℝ) ≤ X := by exact_mod_cast p
  have a : (0:ℝ) < Y := by positivity
  have u := a.trans_le b
  have t := log_le_sub_one_of_pos (div_pos u a)
  rw [log_div u.ne' a.ne',← div_self a.ne',← sub_div,le_div_iff₀ a] at t
  rw [cost,abs_of_nonpos (sub_nonpos.mpr (log_le_log a b))]
  linarith only [mul_le_mul_of_nonneg_right t (rate_pos h).le,
    mul_le_mul_of_nonneg_left (allowance_rate hm hh n h) (sub_nonneg.mpr b)]

/-- One prediction for every prefix, allowing an arbitrary lower set
and any union of residue pairs. -/
theorem initial_segment (x : 2^(2*h) ≤ X) (p : Y ≤ X) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) :
    |count (select L S m 0 0) Y - Y*main L S m X| ≤ X*allowance m n H h := by
  let A := select L S m 0 0
  by_cases y : 2^h ≤ Y
  · have a := (Nat.two_pow_pos h).trans_le y
    have z := cutoff (y.trans p) y hn b hm down S
    have t : count A Y = Y*freq A Y := (mul_div_cancel₀ (count A Y)
      (by positivity : (Y:ℝ) ≠ 0)).symm
    change |count A Y - Y*main L S m X| ≤ _
    rw [t,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (Y:ℝ))]
    exact (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg Y)).trans (absorb a p hm b.1 n h)
  obtain ⟨l,r⟩ := count_range A Y
  obtain ⟨u,v⟩ := main_bound L S m X
  have c : (Y:ℝ)*main L S m X ≤ Y := mul_le_of_le_one_right (by positivity) v
  have f : |count A Y - Y*main L S m X| ≤ Y := by
    rw [abs_le]
    constructor <;> linarith only [l,r,c,mul_nonneg (Nat.cast_nonneg Y) u]
  have g : (Y:ℝ) ≤ (2^h:ℕ) := by exact_mod_cast (not_le.mp y).le
  have k : (↑(2^h:ℕ):ℝ)*(2^h:ℕ) ≤ X := by
    rw [two_mul,pow_add] at x
    exact_mod_cast x
  have w := mul_le_mul_of_nonneg_left (one_le_rate (show 2^h ≤ 2^h from le_rfl))
    (Nat.cast_nonneg (α:=ℝ) (2^h))
  have z := mul_le_mul_of_nonneg_right k (rate_pos h).le
  have d := mul_le_mul_of_nonneg_left (allowance_rate hm b.1 n h) (Nat.cast_nonneg (α:=ℝ) X)
  apply f.trans
  linarith only [g,w,z,d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (rate_pos h).le]

theorem interval (x : 2^(2*h) ≤ X) (a l : ℕ) (p : a+l ≤ X) (hn : 0 < n)
    (b : Accuracy n H) (hm : 0 < m) (down : Lower L) (S : Test) :
    |(∑ i ∈ range l, obs (select L S m 0 0) (a+i+1)) - l*main L S m X| ≤
      2*X*allowance m n H h := by
  have f := initial_segment x p hn b hm down S
  have g := initial_segment x (show a ≤ X by omega) hn b hm down S
  rw [count,sum_range_add,Nat.cast_add] at f
  rw [count] at g
  rw [abs_le] at f g ⊢
  constructor <;> linarith only [f.1,f.2,g.1,g.2]

end
end ConjectureLab.Collatz.ClockLaw
