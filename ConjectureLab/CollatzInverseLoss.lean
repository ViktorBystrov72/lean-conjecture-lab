module

public import ConjectureLab.CollatzInverseContributions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Shortest times and the excess over the cycle bound

The final excess covers the loss of every intervening segment
and the scaled initial excess. If there is no loss and the start
is odd, the whole path has the least possible time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem part_tail (unit : ¬3 ∣ y) (d : ℕ) :
    part y d + ∑' i, best y (i+1+d) = total y - 1 := by
  have s : Summable fun i => best y (i+1) := (summable_nat_add_iff 1).mpr (converges unit)
  rw [← tail_sum unit,← s.sum_add_tsum_nat_add d]
  simp only [part,show ∀ i, i+d+1=i+1+d from fun i => by omega]

theorem budget (unit : ¬3 ∣ x) (h : Path t d x y) :
    loss y t d x + excess x * gain t d ≤ excess y := by
  have v : ¬3 ∣ y := h.1 ▸ unit_orbit unit _
  have s : Summable fun i => best x (i+1) := (summable_nat_add_iff 1).mpr (converges unit)
  have w : Summable fun i => best y (i+1+d) :=
    (summable_nat_add_iff 1 (f := fun i => best y (i+d))).mpr
      ((summable_nat_add_iff d).mpr (converges v))
  have b := (s.mul_right (gain t d)).tsum_le_tsum (fun i => transport unit h (i+1)) w
  rw [s.tsum_mul_right,tail_sum unit] at b
  unfold excess loss
  linarith only [b,part_tail v d]

theorem loss_zero_price (odd : x%2 = 1) (h : Path t d x y)
    (zero : loss y t d x = 0) : cost d y = t := by
  cases t with
  | zero => have e : d=0 := h.2.symm; rw [e,cost_zero]
  | succ t =>
    let b := oddSteps t (shortcut x)
    have p : Path t b (shortcut x) y := ⟨h.1,rfl⟩
    have ed : d = b+1 := by simpa [oddSteps,odd,b] using h.2.symm
    subst d
    rw [loss_odd _ _ _ (by omega : x%2≠0)] at zero
    apply (cost_le h).antisymm
    by_contra! short
    have lt : gain (t+1) (b+1) < best y (b+1) := by
      unfold best gain
      exact div_lt_div_of_pos_left (by positivity) (by positivity)
        (pow_lt_pow_right₀ (by norm_num) short)
    linarith only [zero,lt,(losses p).1]

theorem optimal_iff (odd : x%2=1) (unit : ¬3 ∣ x) :
    Primitive x ↔ ∀ t d y, Path t d x y → cost d y = t := by
  constructor
  · intro a t d y h
    exact optimal a (h.1 ▸ unit_orbit unit t) h
  · rintro all ⟨d,c⟩
    have pos : 0 < x := by omega
    obtain ⟨t,y,r⟩ := read_exists pos (d+1)
    have q := Frontier.path_to_odd pos r.1 r.2
    have b := (r.can_iff pos (by omega)).mp (c.later (Nat.le_succ d))
    rw [all t _ y q] at b
    omega

end
end InverseMass
end ConjectureLab.Collatz
