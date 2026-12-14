module

public import ConjectureLab.CollatzWheelStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One schedule up to the choice of the first visit

At the least marked phase each proper prefix takes the lower
integer choice. The rational and irrational floors agree for
all proper prefixes. The closing step uses the rational value.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i j : ℕ}

theorem Schedule.floor (s : Schedule n w) (lt : i < n) :
    ⌊i*angle⌋₊ = i*w/n := by
  rcases Nat.eq_zero_or_pos i with e|ip
  · simp [e]
  let a := ⌊i*angle⌋₊
  have nn : (0:ℝ) < n := by exact_mod_cast s.pos
  have ii : (0:ℝ) < i := by exact_mod_cast ip
  have lo : (a:ℝ) ≤ i*angle := Nat.floor_le (mul_nonneg ii.le angle_pos.le)
  have hi : (i:ℝ)*angle < a+1 := Nat.lt_floor_add_one _
  have up : (n:ℝ)*angle < w := sub_pos.mp s.above
  have iw : (i:ℝ)*angle < w :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast lt) angle_pos).trans up
  have aw : a+1 ≤ w := by exact_mod_cast (lo.trans_lt iw)
  have f : i*w < n*(a+1) := by
    rcases s.test ip lt aw with ⟨l,_⟩|⟨_,l⟩
    · unfold excess at l
      push_cast at l
      linarith only [l,hi]
    · exact l
  have g : n*a < i*w := by
    have k : (n:ℝ)*a < i*w := by
      linarith only [mul_le_mul_of_nonneg_left lo nn.le,mul_lt_mul_of_pos_left up ii]
    exact_mod_cast k
  exact (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact g.le)
    (by rwa [Nat.mul_comm _ n])).symm

theorem Schedule.weight_le (s : Schedule n w) : w ≤ n := by
  have z : (w:ℝ) < n+1 := by
    have q := s.small
    unfold excess at q
    linarith only [q,mul_lt_mul_of_pos_left ReturnRotation.angle_lt (show (0:ℝ)<n by exact_mod_cast s.pos)]
  exact Nat.le_of_lt_succ (by exact_mod_cast z)

theorem Listing.time (l : Listing X p u n w T) (le : i ≤ n) :
    T i + position (X 0) = 19*i+27*(i*w/n)+position (X (T i)) := by
  rcases lt_or_eq_of_le le with lt|e
  · rcases Nat.eq_zero_or_pos i with e|ip
    · simp [e,l.first]
    have lo := l.strict ip le
    have hi := l.strict lt le_rfl
    rw [l.first] at lo
    rw [l.last] at hi
    obtain ⟨_,v,k⟩ := l.spec _ le
    obtain ⟨b,a,c⟩ := l.cross l.start v lo hi
    have f := l.least _ hi v
    rcases c.adjust with ⟨_,z⟩|⟨bad,_⟩
    · rw [k,l.rules.floor lt] at z
      rwa [k,z] at a
    · exact (bad.not_ge f).elim
  · subst i
    rw [l.last,l.loop,Nat.mul_div_cancel_left w l.rules.pos,l.elapsed]

theorem Listing.pair (l : Listing X p u n w T) (lt : i < j) (hi : j < n) :
    ∃ b, i*w/n+b=j*w/n ∧ Crossing n w (X (T i)) (X (T j)) (j-i) b := by
  have a := l.strict lt hi.le
  have z := l.strict hi le_rfl
  rw [l.last] at z
  obtain ⟨_,v,f⟩ := l.spec i (lt.trans hi).le
  obtain ⟨_,u',g⟩ := l.spec j hi.le
  have e : fromTime X (T i) (T j-T i) = X (T j) := by rw [fromTime,Nat.add_sub_of_le a.le]
  have c : Visit (fromTime X (T i) (T j-T i)) := by rwa [e]
  obtain ⟨b,o,q⟩ := (l.turn (T i)).cross v c (by omega) (by omega)
  have r := visits_add X (T i) (T j-T i)
  rw [Nat.add_sub_of_le a.le,g,f] at r
  have t : visits (fromTime X (T i)) (T j-T i)=j-i := by omega
  rw [e,t] at o q
  refine ⟨b,?_,q⟩
  rw [show fromTime X (T i) 0=X (T i) by rfl] at o
  have := l.time hi.le
  have := l.time (lt.trans hi).le
  omega

end
end RecordWheel
end ConjectureLab.Collatz
