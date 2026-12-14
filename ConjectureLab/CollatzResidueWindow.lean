module

public import ConjectureLab.CollatzResidueFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Three possible first odd counts from a later visit
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

/-- Lower test on the first count using any later power 2^b
in the restored orbit, seen at odd count r. -/
def compatible (x r b j : ℕ) : Prop := x*3^j * 4^r ≤ 2^b * 4^j

theorem three_advantage (h : j+3 ≤ d) : 2*3^d * 4^j ≤ 3^j * 4^d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  have a : 2*3^3*3^i ≤ 4^3*4^i :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = (3^j*4^j)*(2*3^3*3^i) := by simp only [pow_add]; ring
    _ ≤ (3^j*4^j)*(4^3*4^i) := Nat.mul_le_mul_left _ a
    _ = _ := by simp only [pow_add]; ring

theorem later_band (c : Clock x t d) (h : orbit grow r x = 2^b) :
    compatible x r b d ∧ ∀ j, compatible x r b j → d ≤ j+2 := by
  have v := (c.member.mp h).2
  have e : 2^b*4^d = 2^t*4^r := by
    rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add,v]
  obtain ⟨l,u⟩ := integer_window c
  constructor
  · rw [compatible,e]
    exact Nat.mul_le_mul_right _ l
  intro j w
  by_contra! a
  have k : j+3 ≤ d := by omega
  have p : 0 < 4^r*4^j := by positivity
  apply (Nat.mul_lt_mul_of_pos_right u p).not_ge
  calc
    _ = (x*4^r)*(2*3^d*4^j) := by ring
    _ ≤ (x*4^r)*(3^j*4^d) := Nat.mul_le_mul_left _ (three_advantage k)
    _ = (x*3^j*4^r)*4^d := by ring
    _ ≤ (2^b*4^j)*4^d := Nat.mul_le_mul_right _ w
    _ = 2^t*(4^r*4^j) := by rw [mul_right_comm,e,mul_assoc]

/-- Two further comparisons resolve any ambiguity in the three possibilities. -/
def choose (x j : ℕ) : ℕ :=
  if update x j ≤ j then j else if update x (j+1) ≤ j+1 then j+1 else j+2

theorem recover_later (c : Clock x t d) (h : orbit grow r x = 2^b) :
    ∃ j, j ≤ r ∧ compatible x r b j ∧ (∀ i < j, ¬compatible x r b i) ∧
      j ≤ d ∧ d ≤ j+2 ∧ choose x j = d := by
  classical
  obtain ⟨v,g⟩ := later_band c h
  have e : ∃ i, compatible x r b i := ⟨d,v⟩
  let j := Nat.find e
  have low : j ≤ d := Nat.find_min' e v
  have u : compatible x r b j := Nat.find_spec e
  have high := g j u
  refine ⟨j,low.trans (c.member.mp h).1,u,fun _ a => Nat.find_min e a,low,high,?_⟩
  simp only [choose,compare_count c]
  split_ifs <;> omega

theorem recover_visit (p : 0 < x) (h : orbit shortcut s x = 1) :
    ∃ j, j ≤ oddSteps s x ∧ compatible x (oddSteps s x) s j ∧
      (∀ i < j, ¬compatible x (oddSteps s x) s i) ∧
      Clock x (slot x (choose x j)) (choose x j) := by
  obtain ⟨t,d,c⟩ := exists_clock p ((reachesOne_iff_shortcut x).mpr ⟨_,h⟩)
  have a := Fusion.one_image (show Path s (oddSteps s x) x 1 from ⟨h,rfl⟩)
  obtain ⟨j,l,u,m,_,_,e⟩ := recover_later c a
  exact ⟨j,l,u,m,by rwa [e,slot_time c]⟩

end
end ResidueBounds
end ConjectureLab.Collatz
