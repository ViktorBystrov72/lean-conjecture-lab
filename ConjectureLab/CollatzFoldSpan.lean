module

public import ConjectureLab.CollatzFoldWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The span of a folded word narrows its endpoint interval

Compare one trace from the pivot to a given position, and the other
from that position to a high rank. The intermediate rank cancels.
The bound depends only on the part of the octave missed by the ranks.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open FoldCode Real

variable {M n i j : ℕ} {Y T Z U : ℕ → ℕ} {k : Fin n}

private theorem Run.phase_grid (r : Run Y T) (h : ∀ t, 2^71 ≤ orbit step t (Y 0))
    (l : n ≤ 665) (a : Pivot M n Y T k) (u : i < n) (v : j < n) :
    ((phase k i:ℝ) - phase k j)*pitch ≤
      log (folded M (Y i)) - log (folded M (Y j)) + 1/10000 := by
  have e : (tick M Y T i:ℝ) - tick M Y T j = (phase k i:ℝ) - phase k j := by
    have f : tick M Y T i - tick M Y T j = (phase k i:ℤ) - phase k j := by
      have := phase_tick a u
      have := phase_tick a v
      omega
    exact_mod_cast f
  rw [← e]
  exact r.folded_grid h M (u.trans_le l) (v.trans_le l)

/-- Only the two levels at the comparison position need to agree. -/
theorem Run.folded_log_gap (r : Run Y T) (s : Run Z U)
    (h : ∀ t, 2^71 ≤ orbit step t (Y 0)) (g : ∀ t, 2^71 ≤ orbit step t (Z 0))
    (l : n ≤ 665) (a : Pivot M n Y T k) (b : Pivot M n Z U k)
    (u : i < n) (v : j < n) (p : Y k ≤ M) (q : Z j ≤ M)
    (e : tier M (Y i) = tier M (Z i)) :
    log (Z i) - log (Y i) ≤ (665 - (phase k j:ℝ))*pitch + 2/10000 := by
  have lo := r.phase_grid h l a u k.isLt
  have hi := s.phase_grid g l b v u
  have z : phase k k = 0 := by have := phase_tick a k.isLt; omega
  rw [z,Nat.cast_zero,log_folded M (by have := r.odd i; omega : 0 < Y i),e] at lo
  rw [log_folded M (by have := s.odd i; omega : 0 < Z i)] at hi
  have yk : 0 < Y k := by have := r.odd k; omega
  have zj : 0 < Z j := by have := s.odd j; omega
  have c := (folded_bounds zj q).1.trans (folded_bounds yk p).2.le
  have d := log_le_log (by unfold folded; positivity : (0:ℝ) < folded M (Z j))
    (Nat.cast_le.mpr c)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by unfold folded; positivity)] at d
  have t : 665*pitch = log 2 := by unfold pitch; ring
  linarith only [lo,hi,d,t]

private theorem small_difference {y z d : ℕ} (a : 0 < y) (b : 0 < z) (c : z ≤ M)
    (h : log z - log y ≤ (d:ℝ)/1000) : 1000*z ≤ 1000*y + d*M := by
  have w := add_one_le_exp (log y - log z)
  rw [exp_sub,exp_log (by positivity),exp_log (by positivity)] at w
  have r : 1 - (d:ℝ)/1000 ≤ (y:ℝ)/z := (by linarith only [h] :
    1 - (d:ℝ)/1000 ≤ log y - log z + 1).trans w
  have l := (le_div_iff₀ (by positivity : (0:ℝ) < z)).mp r
  have u : ((d*z:ℕ):ℝ) ≤ ((d*M:ℕ):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_left d c)
  rw [Nat.cast_mul,Nat.cast_mul] at u
  have f : 1000*(z:ℝ) ≤ 1000*y + d*(M:ℝ) := by linarith only [l,u]
  exact_mod_cast f

/-- Convert a witnessed high rank to an integer bound on the difference. -/
theorem Run.folded_gap {d : ℕ} (r : Run Y T) (s : Run Z U)
    (h : ∀ t, 2^71 ≤ orbit step t (Y 0)) (g : ∀ t, 2^71 ≤ orbit step t (Z 0))
    (l : n ≤ 665) (a : Pivot M n Y T k) (b : Pivot M n Z U k)
    (p : ∀ m < n, Y m ≤ M) (q : ∀ m < n, Z m ≤ M)
    (e : ∀ m < n, tier M (Y m) = tier M (Z m))
    (u : i < n) (v : j < n)
    (w : (665 - (phase k j:ℝ))*pitch + 2/10000 ≤ (d:ℝ)/1000) :
    1000*Z i ≤ 1000*Y i + d*M := by
  apply small_difference (by have := r.odd i; omega) (by have := s.odd i; omega) (q i u)
  exact (r.folded_log_gap s h g l a b u v (p _ k.isLt) (q j v) (e i u)).trans w

end ConjectureLab.Collatz.Returns
