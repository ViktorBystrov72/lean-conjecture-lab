module

public import ConjectureLab.CollatzTallyStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exact prefix count for paths and laps

Use the vertices of a binary reference lap, with multiplicity.
The reference and the tested path can have arbitrary allowed
binary moves, including odd deletions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {X Y : ℕ → ℕ} {p u i z w t q v : ℕ}

def High (X : ℕ → ℕ) (p z : ℕ) : Prop := ∀ i < p, X i ≤ 3*z

def hits (X : ℕ → ℕ) (p z : ℕ) := ∑ i ∈ range p, bit (X i) z

def total (X : ℕ → ℕ) (p : ℕ) (Y : ℕ → ℕ) (t : ℕ) := ∑ j ∈ range t, hits X p (Y j)

theorem cycle_sum (c : Lap X p u) (f : ℕ → ℕ) :
    ∑ i ∈ range p, f (X (i+1)) = ∑ i ∈ range p, f (X i) := by
  have eq := sum_range_succ' (fun i => f (X i)) p
  rw [sum_range_succ,c.loop] at eq
  exact (Nat.add_right_cancel eq).symm

theorem step_count (c : Lap X p u) (hi : High X p z) (zw : Allowed z w) :
    potential X p w + u + hits X p z = potential X p z + p*rise z w := by
  let H := offset X p
  have one (i : ℕ) (lt : i ∈ range p) :
      scale H (X (i+1)) w + rise (X i) (X (i+1)) + bit (X i) z =
      scale H (X i) z + rise z w := by
    have li := mem_range.mp lt
    apply change (c.edge i li) zw _ (hi i li)
    rcases lt_or_eq_of_le (show i+1 ≤ p from li) with a|e
    · exact below_offset a
    · rw [e,c.loop]
      exact below_offset (Nat.zero_lt_of_lt li)
  have all := sum_congr rfl one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,
    cycle_sum c (fun x => scale H x w)] at all
  rw [← c.total]
  simpa only [potential,weight,hits,H,smul_eq_mul] using all

theorem count (c : Lap X p u) (hi : ∀ j < t, High X p (Y j))
    (walk : ∀ j < t, Allowed (Y j) (Y (j+1))) :
    potential X p (Y t) + t*u + total X p Y t = potential X p (Y 0) + p*weight Y t := by
  induction t with
  | zero => simp [total,weight]
  | succ t ih =>
    have prev := ih (fun j lt => hi j (by omega)) (fun j lt => walk j (by omega))
    have tick := step_count c (hi t (Nat.lt_succ_self _)) (walk t (Nat.lt_succ_self _))
    have eq : total X p Y (t+1) = total X p Y t + hits X p (Y t) := sum_range_succ _ _
    rw [eq,weight_next,Nat.succ_mul,Nat.mul_add]
    omega

theorem determinant (c : Lap X p u) (d : Lap Y q v) (hi : ∀ j < q, High X p (Y j)) :
    q*u + total X p Y q = p*v := by
  have h := count c hi d.edge
  rw [d.loop,d.total,Nat.add_assoc,Nat.add_left_cancel_iff] at h
  exact h

theorem comparison (c : Lap X p u) (d : Lap Y q v) (hi : ∀ j < q, High X p (Y j)) :
    q*u ≤ p*v := by
  have := determinant c d hi
  omega

end
end Tally
end ConjectureLab.Collatz
