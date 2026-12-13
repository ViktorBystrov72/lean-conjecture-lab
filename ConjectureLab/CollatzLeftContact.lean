module

public import ConjectureLab.CollatzLeftCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# When the adjusted scale increases

Test a single ternary prefix at the input of the binary move.
The converse uses either membership of its destination in the region
or a numerical height comparison.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

def Contact (x z w : ℕ) : Prop := z%2 = 1 ∧ ∃ a : ℕ, x/3^a = 2*w

theorem prefix_iff : x/3^a = k ↔ 3^a*k ≤ x ∧ x < 3^a*(k+1) := by
  rw [show x/3^a=k ↔ k ≤ x/3^a ∧ x/3^a < k+1 by omega,
    Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
    mul_comm k,mul_comm (k+1)]

theorem contact_forces (h : Region A) (xy : Allowed x y) (g : Lower A z b w)
    (large : w ≤ 3^H) (f : Contact x z w) :
    rankAt H x z + rise x y < rankAt H y w + b := by
  obtain ⟨odd,a,d⟩ := f
  obtain ⟨low,high⟩ := prefix_iff.mp d
  have le : rankAt H x z ≤ H+b+a := by
    rw [rank_le (h.positive g.src.1),add_right_comm,pow_add,pow_add,mul_assoc _ _ z,
      g.rounding,odd,mul_assoc]
    exact Nat.mul_le_mul_left _ high
  apply lt_of_le_of_lt (Nat.add_le_add_right le _)
  rw [← not_le,rank_add_le (h.positive g.dst.1) large,not_le]
  rw [add_assoc,pow_add,mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  have e : 3^(a+rise x y)*(2*w) < 2*(y+1) := by
    rw [add_comm,pow_add,mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le low)
      (by positivity)) (rise_bounds xy).2
  rw [mul_left_comm] at e
  omega

theorem contact_depth (h : Region A) (xy : Allowed x y) (g : Lower A z b w)
    (safe : A y ∨ w ≤ 3*y)
    (one : 3^(H+b)*(3^rise x y*(x+1)) ≤ 3^j*(2*w+z%2))
    (two : 3^j*w < 3^(H+b)*(y+1)) : H+b ≤ j := by
  by_contra! lt
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le lt.le
  rw [e,pow_add,mul_assoc] at one two
  have l := Nat.le_of_mul_le_mul_left one (by positivity)
  have r := Nat.lt_of_mul_lt_mul_left two
  have step : 3^d*(2*y+1) ≤ 2*w+z%2 :=
    le_trans (Nat.mul_le_mul_left _ (rise_bounds xy).1) l
  have pd : 0 < d := by omega
  have big : 3 ≤ 3^d := Nat.le_self_pow pd.ne' 3
  have lo : 3^d*y < w := by rw [mul_add,mul_one,mul_left_comm] at step; omega
  rcases safe with ay|hi
  · have eq := prefix_iff.mpr ⟨lo.le,r⟩
    exact g.dst.excludes h pd (by rw [eq]; exact ay)
  · exact not_lt_of_ge (hi.trans (Nat.mul_le_mul_right _ big)) lo

theorem prefix_move (xy : Allowed x y)
    (l : 3^a*(2*w) ≤ 2*y) (r : 3^rise x y*(x+1) ≤ 3^a*(2*w+1)) :
    ∃ d : ℕ, x/3^d=2*w := by
  have t : rise x y ≤ a := by
    by_contra! lt
    have e := (rise_bounds xy).1
    unfold rise at lt r e
    split at lt <;> rename_i h
    · omega
    · have : a=0 := by omega
      rw [this,pow_zero,one_mul] at l r
      rcases xy with f|⟨o,f⟩
      · contradiction
      · simp only [ite_eq_right h,pow_one] at r
        omega
  obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le t
  refine ⟨d,prefix_iff.mpr ?_⟩
  have low := lt_of_le_of_lt l (rise_bounds xy).1
  rw [ed,pow_add,mul_assoc] at low r
  have g := Nat.lt_of_mul_lt_mul_left low
  have e := Nat.le_of_mul_le_mul_left r (by positivity)
  omega

theorem forces_contact (h : Region A) (xy : Allowed x y) (g : Lower A z b w)
    (safe : A y ∨ w ≤ 3*y) (big : z ≤ 3^H) (large : w ≤ 3^H)
    (incr : rankAt H x z + rise x y < rankAt H y w + b) : Contact x z w := by
  have one := compare_ahead (x := x) (y := y) g
    ((rank_add_le (h.positive g.src.1) big).mp le_rfl)
  rw [← not_le,rank_add_le (h.positive g.dst.1) large,not_le] at incr
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (contact_depth h xy g safe one incr)
  rw [ea,pow_add _ (H+b),mul_assoc] at one incr
  have le := Nat.le_of_mul_le_mul_left one (by positivity)
  have lt := Nat.lt_of_mul_lt_mul_left incr
  have low : 3^a*(2*w) ≤ 2*y := by rw [mul_left_comm]; omega
  have odd : z%2=1 := by
    by_contra! no
    rw [show z%2=0 by omega,add_zero] at le
    exact not_lt_of_ge (le.trans low) (rise_bounds xy).1
  rw [odd] at le
  exact ⟨odd,prefix_move xy low le⟩

end
end CutPairs
end ConjectureLab.Collatz
