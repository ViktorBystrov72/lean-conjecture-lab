module

public import ConjectureLab.CollatzStripTie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering every exit from a closed path

A periodic odd point ending in 101 supplies a tied exit by deleting
the last two bits. More generally, lift any odd input one or more
times. If the resulting point is periodic, the original input gives
a tied exit. Strict exits are precisely the strict binary returns.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem tie_of_lift (o : x%2=1) (pos : 0<a) (pu : 0<u)
    (cy : Path p u (liftOdd a x) (liftOdd a x)) : Tie p u x := by
  let y := liftOdd a x
  have ey : 3*y+1 = 2^(2*a)*(3*x+1) := by rw [pow_mul]; exact liftOdd_formula _ _
  have oy : y%2=1 := liftOdd_odd o a
  have e : grow y = 2^(2*a)*grow x := by rw [grow_odd oy,grow_odd o,ey]
  have g : orbit grow u y = 2^p*y := image_of_path cy
  have f := scaled_iterates e pu
  rw [g] at f
  have s : Strip p u x := by
    have m : 1 < (2:ℕ)^(2*a) := one_lt_pow₀ (by decide) (by omega)
    have lo : 2^(2*a)*x < y := by nlinarith only [ey,m]
    have hi : y < 2^(2*a)*(x+1) := by nlinarith only [ey,m]
    constructor
    · apply Nat.lt_of_mul_lt_mul_left (a:=2^(2*a))
      rw [← f,mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left lo (by positivity)
    · apply Nat.lt_of_mul_lt_mul_left (a:=2^(2*a))
      rw [← f,mul_left_comm (2^(2*a))]
      exact Nat.mul_lt_mul_of_pos_left hi (by positivity)
  have eq : orbit grow u (shortcut x) = 2^p * shortcut x := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2*a))
    apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
    rw [mul_left_comm 2,← double_image,odd_double o,← grow_odd o,← grow_scale,← e,
      ← grow_commute,g]
    have h : grow (2^p*y) = 2^p*grow y := grow_scale 1 p y
    rw [h,e,grow_odd o,← odd_double o]
    ring
  exact ⟨⟨s,fun h => h.1.ne eq.symm⟩,eq⟩

theorem tie_iff (pu : 0<u) :
    (∃ x, Tie p u x) ↔ ∃ y, y%8=5 ∧ Path p u y y := by
  constructor
  · rintro ⟨_,h⟩
    exact h.at_five
  · rintro ⟨y,oy,g⟩
    refine ⟨y/4,tie_of_lift (a:=1) (by omega) (by decide) pu ?_⟩
    rwa [show liftOdd 1 (y/4)=y by simp [liftOdd]; omega]

theorem strict_sink (h : Return p u x k a y) : Sink p u x := by
  refine ⟨?_,fun g => h.down.next.not_ge g.1.le⟩
  rw [Strip,image_of_path h.segment]
  refine ⟨h.discrepancy,?_⟩
  rw [← h.length,pow_add,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by nlinarith only [h.high,Nat.two_pow_pos a]) (by positivity)

theorem Sink.kind (h : Sink p u x) : Down p u x ∨ Tie p u x := by
  rcases h.exit.eq_or_lt with e|l
  · exact .inr ⟨h,e⟩
  · exact .inl ⟨h.member.1.le,l⟩

theorem nonempty_iff (pu : 0<u) :
    (∃ x, Strip p u x) ↔ (∃ x k a y, Return p u x k a y) ∨
      (∃ y, y%8=5 ∧ Path p u y y) := by
  rw [← tie_iff pu]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,z,_,s⟩ := h.terminal
    exact s.kind.imp (fun g => ⟨z,g.returns⟩) (fun g => ⟨z,g⟩)
  · rintro (⟨x,_,_,_,h⟩|⟨x,g⟩)
    · exact ⟨x,(strict_sink h).member⟩
    · exact ⟨x,g.1.member⟩

end
end PrefixForest
end ConjectureLab.Collatz
