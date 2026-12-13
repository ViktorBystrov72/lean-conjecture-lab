module

public import ConjectureLab.CollatzStripCodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Closing the path by binary deletion

At the next odd input after u rises, binary truncation recovers the
starting value. This gives a closed walk with exactly the two chosen
labels, hence the rise-rate gap applies to every strip member.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem Strip.prefix (h : Strip p u x) (f : Read u x k y) :
    y / 2^(p-k) = x := by
  have e : 2^p=2^k*2^(p-k) := by rw [← pow_add,Nat.add_sub_of_le (h.shorter f).le]
  have lo := h.1
  have hi := h.2
  rw [e,mul_assoc,f.1] at lo
  rw [e,mul_assoc,f.1] at hi
  exact le_antisymm (Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact Nat.lt_of_mul_lt_mul_left hi)))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [mul_comm]; exact (Nat.lt_of_mul_lt_mul_left lo).le))

theorem Strip.lap (h : Strip p u x) (f : Read u x k y) :
    Markers.Lap (track x k) p u where
  edge i _ := track_steps _ _ _
  loop := by
    have g := path_to_odd h.pos f.1 f.2
    rw [track_first x k (Nat.zero_le _)]
    change track x k p=x
    calc
      _ = track x k (k+(p-k)) := by rw [Nat.add_sub_of_le (h.shorter f).le]
      _ = x := by rw [track_last,g.1,h.prefix f]
  total := by rw [track_weight,min_eq_right (h.shorter f).le,(path_to_odd h.pos f.1 f.2).2]

theorem Strip.large (h : Strip p u x) : 3 ≤ x := by
  by_contra! lt
  obtain ⟨j,rfl⟩ : ∃ j, x=2^j := by
    rcases (show x=1 ∨ x=2 by have := h.pos; omega) with e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
  have e := h.1
  rw [grow_powers,← pow_add] at e
  have c : p+j < j+2*u := lt_of_not_ge fun le =>
    e.not_ge (Nat.pow_le_pow_right (by decide) le)
  exact h.not_dvd (by rw [grow_powers]; exact Nat.pow_dvd_pow 2 (by omega))

theorem Strip.rate (h : Strip p u x) : 17*p ≤ 27*u := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have l := h.lap f
  have high (i : ℕ) (hi : i ≤ p) : 3 ≤ track x k i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [l.loop,track_first _ _ (Nat.zero_le _)]
      exact h.large
    | of_succ j lt ih =>
      rcases l.edge j lt with e|⟨o,e⟩ <;> omega
  rcases Cuts.gap (l.path (A := fun n => 3 ≤ n) high) h.time with ⟨_,_,e⟩|⟨_,e⟩ <;> omega

theorem Strip.gap (h : Strip p u x) : 3^u < 2^p := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have a := (Markers.transfer x k).upper
  have g := path_to_odd h.pos f.1 f.2
  rw [g.1,g.2,mul_add (2^k),mul_one,← f.1,h.eq] at a
  have b := (h.small_digit f).2
  apply lt_of_le_of_ne _ (powers_ne h.time u)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos x)
  rw [Nat.succ_eq_add_one,mul_add (2^p),mul_one]
  omega

theorem Strip.height (h : Strip p u x) : x+1 < 3^p := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have g := path_to_odd h.pos f.1 f.2
  have a := (shortcut_envelope k x).2
  rw [g.1,g.2,mul_add,mul_one,← f.1] at a
  have diff := Nat.mul_le_mul_right x (show 3^u+1 ≤ 2^p from h.gap)
  rw [add_mul,one_mul] at diff
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 3) (h.shorter f)
  have e := h.1
  nlinarith only [a,diff,e,lt,Nat.two_pow_pos k]

end
end PrefixForest
end ConjectureLab.Collatz
