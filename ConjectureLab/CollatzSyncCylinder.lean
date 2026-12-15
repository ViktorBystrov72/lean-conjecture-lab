module

public import ConjectureLab.CollatzSyncDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds for conditioned tails including the binary boundary
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ}

def conditionalTail (D t b r : ℕ) :=
  avg (t-b) (fun z => failure t D (2^b*z+r))

theorem conditioned_lower (p : 0 < k) (v : 2^k ≤ D+1) (l : b ≤ k)
    (u : k ≤ t) (q : r < 2^b) :
    (k:ℝ) ≤ √((k:ℝ)^2+3*((t-k:ℕ):ℝ))*conditionalTail D t b r := by
  unfold conditionalTail
  rw [show t-b=k-b+(t-k) by omega,avg_split,← Mass.scale]
  conv => lhs; rw [← avg_const (k-b) (k:ℝ)]
  unfold avg
  simp only
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i g
  have a := Nat.mul_le_mul_left (2^b) (show i+1 ≤ 2^(k-b) from mem_range.mp g)
  rw [mul_add,mul_one,← pow_add,Nat.add_sub_of_le l] at a
  have e := extremes_lower p v ((Nat.add_lt_add_left q (2^b*i)).trans_le a) (t-k)
  rw [Nat.add_sub_of_le u] at e
  have c (z : ℕ) : 2^b*(2^(k-b)*z+i)+r = 2^k*z+(2^b*i+r) := by
    rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le l,add_assoc]
  simp_rw [c]
  exact e

/-- Already a pair can retain a gap as large as the number of prescribed digits. -/
theorem boundary_lower (a : 0 < b) (l : b ≤ t) (h : 1 ≤ D) :
    (b:ℝ) ≤ √((b:ℝ)^2+3*((t-b:ℕ):ℝ))*conditionalTail D t b (2^b-1) := by
  let P : Node := ⟨0,b,orbit shortcut b (2^b),orbit shortcut b (2^b-1)⟩
  have v := pair_lower P a (t-b)
  rw [walk_live] at v
  refine v.trans (mul_le_mul_of_nonneg_left ((avg _).mono ?_) (sqrt_nonneg _))
  intro z
  apply mark_mono
  intro g e
  apply g
  have d := run_eq e h (Nat.zero_le _)
  rw [add_assoc, Nat.sub_add_cancel (Nat.two_pow_pos b),add_zero,
    ← Nat.add_sub_of_le l,translated,translated,Positions.all_odd] at d
  have q : oddSteps b (2^b) = 0 := by
    simpa only [mul_one] using (halves b 1).2
  simp only [q] at d
  simpa only [P,Node.left,Node.right,zero_add] using d

end
end ConjectureLab.Collatz.Synchronization
