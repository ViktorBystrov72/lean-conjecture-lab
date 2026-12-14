module

public import ConjectureLab.CollatzDelaySpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform 261-step bound below the cutoff
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def hits : ℕ → ℕ → Bool
  | 0,x => decide (x=1)
  | j+1,x => if x=1 then true else hits j (step x)

theorem hits_spec (h : hits t x = true) : ∃ i ≤ t, orbit step i x = 1 := by
  induction t generalizing x with
  | zero => exact ⟨0,le_rfl,of_decide_eq_true h⟩
  | succ t ih =>
    rw [hits] at h
    split at h
    · exact ⟨0,Nat.zero_le _,by assumption⟩
    obtain ⟨i,q,e⟩ := ih h
    exact ⟨i+1,by omega,e⟩

def block : ℕ → ℕ → Bool
  | 0,x => decide (x=0) || hits 261 x
  | k+1,x => block k x && block k (x+2^k)

theorem block_spec (h : block k n = true) (p : 0 < x)
    (l : n ≤ x) (u : x < n+2^k) : hits 261 x = true := by
  induction k generalizing n with
  | zero =>
    have e : n=x := by rw [pow_zero] at u; omega
    simpa [block,e,p.ne'] using h
  | succ k ih =>
    rw [block,Bool.and_eq_true] at h
    rw [pow_succ] at u
    rcases lt_or_ge x (n+2^k) with z|z
    · exact ih h.1 l z
    exact ih h.2 z (by omega)

theorem block_join (h : block k x = true) (g : block k (x+2^k) = true) :
    block (k+1) x = true := by rw [block,h,g]; rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
theorem low_table : block 13 0 = true := by
  iterate 6 all_goals apply block_join
  all_goals decide +kernel

theorem low_clock (p : 0 < x) (l : x < 8192) :
    ∃ i ≤ 261, orbit step i x = 1 := by
  exact hits_spec (block_spec low_table p (Nat.zero_le _) l)

end
end Delays
end ConjectureLab.Collatz
