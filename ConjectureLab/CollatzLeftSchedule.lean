module

public import ConjectureLab.CollatzLeftBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The schedule of individual contact labels

Each occurrence selects a unique position modulo the period.
Testing a whole ternary cylinder at once gives the change of
depth on a path where the same position occurs at both ends.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

theorem left_round (h : Region A) (ax : A x) (f : Leaf A z)
    (lt : 3^a*x < 3^b*z) : 3^a*(x+1) ≤ 3^b*z := by
  rcases le_or_gt a b with le|gt
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add,mul_assoc] at lt ⊢
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left lt))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le gt.le
    rw [pow_add,mul_assoc] at lt ⊢
    apply Nat.mul_le_mul_left
    by_contra! no
    have eq := prefix_iff.mpr ⟨(Nat.lt_of_mul_lt_mul_left lt).le,no⟩
    exact f.excludes h (show 0 < d by omega) (eq.symm ▸ ax)

theorem LowerCycle.tile (c : LowerCycle A Z B q) (h : Region A) (ax : A x)
    (head : y/3^a=x) : height Z q y = height Z q x + q*a := by
  obtain ⟨lo,hi⟩ := prefix_iff.mp head
  have row (j : ℕ) (hj : j ∈ range q) :
      rankAt (offset Z q) y (Z j) = rankAt (offset Z q) x (Z j) + a := by
    have pz := c.positive h j
    have big := (Nat.le_succ _).trans (below_offset (X := Z) (mem_range.mp hj))
    apply le_antisymm
    · rw [rank_le pz,pow_add,mul_comm _ (3^a),mul_assoc]
      have e := Nat.mul_le_mul_left (3^a)
        ((rank_le (H := offset Z q) (x := x) pz).mp le_rfl)
      rw [Nat.mul_left_comm] at e
      exact (Nat.mul_le_mul_left _ hi).trans e
    · rw [rank_add_le pz big]
      apply left_round h ax (c.inside _)
      rw [pow_add,mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le lo) (by positivity)).trans_le
        ((rank_le pz).mp le_rfl)
  have e := sum_congr rfl row
  rw [sum_add_distrib,sum_const,card_range] at e
  exact e

def Tag (Z : ℕ → ℕ) (q x i a : ℕ) :=
  i < q ∧ Z i%2=1 ∧ x/3^a=2*Z (i+1)

theorem tag_iff : Marked Z q x ↔ ∃ i a, Tag Z q x i a := by
  unfold Marked Tag Contact
  grind

theorem LowerCycle.tag_value (c : LowerCycle A Z B q) (h : Region A) (f : Tag Z q x i a) :
    height Z q x = origin Z q (Z i)+q*(B i+a) := by
  obtain ⟨_,odd,head⟩ := f
  have ax : A (2*Z (i+1)) := by
    apply h.binary
    rw [show 2*Z (i+1)/2=Z (i+1) by omega]
    exact (c.inside _).1
  have eq : 2*Z (i+1)+1 = 3^B i*(Z i-1+1) := by
    rw [Nat.sub_add_cancel (c.positive h i),(c.edge i).rounding,odd]
  rw [c.tile h ax head,height_add Z q eq,origin,Nat.mul_add,add_assoc]

theorem LowerCycle.schedule (c : LowerCycle A Z B q) (h : Region A)
    (walk : ∀ k < p, Allowed (X k) (X (k+1))) (safe : ∀ k < p, Safe A Z q (X (k+1)))
    (l : Tag Z q (X 0) i a) (r : Tag Z q (X p) j b) :
    (i+p)*levels B q ≡ j*levels B q+total Z q X p [MOD q] := by
  have path := c.path h walk safe
  rw [c.tag_value h l,c.tag_value h r] at path
  have e : (i+p)*levels B q + q*(levels B j+B j+b) =
      j*levels B q+total Z q X p+q*(levels B i+B i+a+weight X p) := by
    have := c.exact h l.1.le
    have := c.exact h r.1.le
    simp only [Nat.mul_add,Nat.add_mul] at path ⊢
    omega
  unfold Nat.ModEq
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n => n%q) e

end
end CutPairs
end ConjectureLab.Collatz
