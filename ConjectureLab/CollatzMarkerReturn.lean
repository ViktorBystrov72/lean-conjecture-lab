module

public import ConjectureLab.CollatzMarkerThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The odd endpoints at a local crossing

At fixed odd count the next shortcut step moves the threshold across
the value of the restored image. Factoring the image gives an actual
shortcut segment followed by a binary truncation back to its start.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {n p u x y k l : ℕ}

/-- Both endpoints are odd. Only the closing truncation may depart
from the ordinary shortcut rule. -/
structure Return (p u x k l y : ℕ) : Prop where
  length : k+l = p
  segment : Path k u x y
  odd : x%2 = 1
  end_odd : y%2 = 1
  low : 2^l*x < y
  high : 3*y+1 < 2^l*(3*x+1)

theorem grow_commute (x u : ℕ) : grow (orbit grow u x) = orbit grow u (grow x) := by
  change orbit grow 1 (orbit grow u x) = orbit grow u (orbit grow 1 x)
  rw [← grow_add,← grow_add, Nat.add_comm]

theorem Down.pair (h : Down p u x) (r : Read u x k y) :
    2^p*x ≤ 2^k*y ∧ 2^k*(3*y+1) < 2^p*(3*x+1) := by
  have eq : grow x = 2^1*shortcut x := by
    rw [grow_odd h.odd,shortcut,h.odd,pow_one]
    simp
    have := h.odd
    omega
  have mul : grow (2^k*y) = 2^k*(3*y+1) := by
    have e := grow_scale 1 k y
    change grow (2^k*y) = 2^k*grow y at e
    rwa [grow_odd (by have := r.2; omega : y%2=1)] at e
  refine ⟨r.1 ▸ (show 2^p*x ≤ orbit grow u x from h.over),?_⟩
  rw [← mul,← r.1,grow_commute,← grow_odd h.odd,eq,grow_scale,Nat.mul_left_comm (2^p)]
  exact Nat.mul_lt_mul_of_pos_left h.next (Nat.two_pow_pos _)

theorem Down.returns (h : Down p u x) : ∃ k l y, Return p u x k l y := by
  have px : 0 < x := by have := h.odd; omega
  obtain ⟨k,y,r⟩ := read_exists px u
  obtain ⟨low,high⟩ := h.pair r
  have lt : k < p := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    nlinarith only [this,low,high]
  obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le lt.le
  rw [el,pow_add,Nat.mul_assoc] at low
  rw [el,pow_add,Nat.mul_assoc (2^k) (2^l)] at high
  have lo := Nat.le_of_mul_le_mul_left low (Nat.two_pow_pos _)
  have hi := Nat.lt_of_mul_lt_mul_left high
  have oy : y%2 = 1 := by have := r.2; omega
  refine ⟨k,l,y,el.symm,path_to_odd px r.1 r.2,h.odd,oy,lt_of_le_of_ne lo ?_,hi⟩
  intro e
  have dv : 2 ∣ 2^l*x := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  rw [e] at dv
  omega

theorem Last.pair (h : Last p u x) (r : Read u x k y) :
    2^p*x ≤ 2^k*y ∧ 2^k*(3*y+1) < 2^p*(3*x+1) := h.down.pair r

theorem Last.returns (h : Last p u x) : ∃ k l y, Return p u x k l y := h.down.returns

theorem Return.down (a : Return p u x k l y) : Down p u x := by
  have root : orbit grow u x = 2^k*y := by
    rw [← a.segment.2,restore,a.segment.1]
  have eq : grow x = 2^1*shortcut x := by
    rw [grow_odd a.odd,shortcut,a.odd,pow_one]
    simp
    have := a.odd
    omega
  have mul : grow (2^k*y) = 2^k*(3*y+1) := by
    have e := grow_scale 1 k y
    change grow _ = 2^k*grow y at e
    rwa [grow_odd a.end_odd] at e
  constructor
  · unfold Over
    rw [root,← a.length,pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ a.low.le
  · have high := Nat.mul_lt_mul_of_pos_left a.high (Nat.two_pow_pos k)
    rw [← Nat.mul_assoc (2^k) (2^l),← pow_add,a.length,← mul,← root,grow_commute,
      ← grow_odd a.odd,eq,grow_scale,Nat.mul_left_comm (2^p)] at high
    exact Nat.lt_of_mul_lt_mul_left high

theorem down_iff : Down p u x ↔ ∃ k l y, Return p u x k l y :=
  ⟨Down.returns,fun ⟨_,_,_,r⟩ => r.down⟩

theorem Return.tail (a : Return p u x k l y) : 3 ≤ l := by
  have b : 4 < 2^l := by nlinarith only [a.low,a.high]
  by_contra! bad
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 2 by omega)
  omega

theorem Return.head (a : Return p u x k l y) : y/2^l = x := by
  have lo := a.low
  have hi := a.high
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    nlinarith
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm]; exact lo.le

theorem Return.exception (a : Return p u x k l y) : y/2 ≠ shortcut y := by
  rw [shortcut,a.end_odd,ite_eq_right (by decide : ¬(1:ℕ)=0)]
  have := a.end_odd
  omega

theorem forced (inj : InjectiveOrbit n) (pn : 0 < n) (near : Near n p u) :
    ∃ i k l y, Last p u (orbit shortcut i n) ∧ Return p u (orbit shortcut i n) k l y := by
  obtain ⟨i,h⟩ := crossing inj pn near
  obtain ⟨k,l,y,a⟩ := h.returns
  exact ⟨i,k,l,y,h,a⟩


end
end Markers
end ConjectureLab.Collatz
