module

public import ConjectureLab.CollatzMinimumHeights
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite first-entry deadline from the minimum at one depth

If every odd endpoint remains high, the normalized image grows
slowly. The resulting deadline covers all positive starts below
a power of two simultaneously.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Hit (L k H : ℕ) :=
  ∀ x < 2^k, 0 < x → ∃ t < H, orbit shortcut t x < L

theorem Hit.weaken (h : Hit L k H) (l : j ≤ k) (u : H ≤ N) : Hit L j N := by
  intro x hx px
  obtain ⟨t,b,g⟩ := h x (hx.trans_le (Nat.pow_le_pow_right (by decide) l)) px
  exact ⟨t,b.trans_le u,g⟩

theorem before_entry (pl : 0 < L) (p : 0 < x) (e : x < 2^k)
    (h : ∀ t < 2*D+k, L ≤ orbit shortcut t x) :
    log (level D x) ≤ log x + D/(3*(L:ℝ)) := by
  induction D with
  | zero => simp [log_initial]
  | succ d ih =>
    obtain ⟨t,y,r⟩ := read_exists p d
    have l : L ≤ y := (h _ ((read_time p e r).trans_le (by omega))).trans_eq
      (Frontier.path_to_odd p r.1 r.2).1
    have a := log_le_log ((by norm_num : (0:ℝ)<1).trans (factor_gt (pl.trans_le l)))
      (factor_le pl l)
    have b := log_le_sub_one_of_pos ((by norm_num : (0:ℝ)<1).trans (factor_gt pl))
    refine le_trans (log_step p r).le ?_
    rw [Nat.cast_add_one,add_div]
    have g := ih (fun i hi => h i (by omega))
    unfold factor at *
    linarith only [a,b,g]

theorem hit_of_minimum (pl : 0 < L)
    (a : (k:ℝ)*log 2 + D/(3*(L:ℝ)) ≤ log (normalized D)) :
    Hit L k (2*D+k) := by
  intro x hx px
  by_contra! h
  have t := log_lt_log (by positivity : 0 < (x:ℝ))
    (show (x:ℝ) < 2^k by exact_mod_cast hx)
  rw [log_pow] at t
  have c := log_le_log (normalized_pos _) (normalized_le px D)
  linarith only [a,t,c,before_entry pl px hx h]

theorem hit_of_frequency (f : D ≤ 163 * (visits 0 D y).card)
    (h : 10000000*(k+1) ≤ D) : Hit 8192 k (2*D+k) := by
  apply hit_of_minimum (by decide)
  have b : (10000000:ℝ)*(k+1) ≤ D := by exact_mod_cast h
  have v : 53*((k:ℝ)*log 2) + log 2 ≤ (D:ℝ)/250000 := by
    linarith only [b,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg k),Nat.cast_nonneg (α := ℝ) k]
  norm_num only [Nat.cast_ofNat]
  linarith only [frequency_gain f,v]

end
end Minima
end ConjectureLab.Collatz
