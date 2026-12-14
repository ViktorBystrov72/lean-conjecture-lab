module

public import ConjectureLab.CollatzRoundJoint
public import ConjectureLab.CollatzResidueWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolving a later visit with one comparison
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}
open Partners
variable {r j : ℕ}

theorem first_ratio (c : Clock x t d) : 9*2^t < 16*(x*3^d) := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  have w : 9^2*3 ≤ (16:ℕ)^2 := by decide
  rw [mul_pow,mul_pow 16]
  exact (Nat.mul_lt_mul_of_pos_left (clock_square c).2 (by decide : 0 < 9^2)).trans_le
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ w)

theorem advantage (h : j+2 ≤ d) : 16*3^d * 4^j ≤ 9*3^j * 4^d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ = (3^j*4^j)*(16*3^2*3^i) := by simp only [pow_add]; ring
    _ ≤ (3^j*4^j)*(9*4^2*4^i) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i))
    _ = _ := by simp only [pow_add]; ring

theorem two_choices (c : Clock x t d) (h : orbit grow r x = 2^b)
    (w : compatible x r b j) : d ≤ j+1 := by
  have v := (c.member.mp h).2
  have e : 2^b*4^d = 2^t*4^r := by
    rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add,v]
  by_contra! a
  have p : 0 < 4^r*4^j := by positivity
  apply (Nat.mul_lt_mul_of_pos_right (first_ratio c) p).not_ge
  calc
    _ = (x*4^r)*(16*3^d*4^j) := by ring
    _ ≤ (x*4^r)*(9*3^j*4^d) := Nat.mul_le_mul_left _ (advantage a)
    _ = 9*((x*3^j*4^r)*4^d) := by ring
    _ ≤ 9*((2^b*4^j)*4^d) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ w)
    _ = _ := by rw [mul_right_comm (2^b),e]; ring

def resolve (x j : ℕ) : ℕ := if update x j ≤ j then j else j+1

theorem two_later (c : Clock x t d) (h : orbit grow r x = 2^b) :
    ∃ j, j ≤ r ∧ compatible x r b j ∧ (∀ i < j, ¬compatible x r b i) ∧
      j ≤ d ∧ d ≤ j+1 ∧ resolve x j = d := by
  obtain ⟨j,l,w,m,k,_,_⟩ := recover_later c h
  have u := two_choices c h w
  refine ⟨j,l,w,m,k,u,?_⟩
  simp only [resolve,compare_count c]
  split <;> omega

theorem two_visit (p : 0 < x) (h : orbit shortcut s x = 1) :
    ∃ j, j ≤ oddSteps s x ∧ compatible x (oddSteps s x) s j ∧
      (∀ i < j, ¬compatible x (oddSteps s x) s i) ∧
      Clock x (slot x (resolve x j)) (resolve x j) := by
  obtain ⟨t,d,c⟩ := exists_clock p ((reachesOne_iff_shortcut x).mpr ⟨_,h⟩)
  have a := Fusion.one_image (show Path s (oddSteps s x) x 1 from ⟨h,rfl⟩)
  obtain ⟨j,l,u,m,_,_,e⟩ := two_later c a
  exact ⟨j,l,u,m,by rwa [e,slot_time c]⟩

end
end ConjectureLab.Collatz.Rounding
