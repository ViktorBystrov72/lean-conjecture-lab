module

public import ConjectureLab.CollatzIncrementSublinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit length bound for every simple segment in a translated interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open Periods

theorem room_for_labels (k : ℕ) : (k+1)*(k+1+3) ≤ 6*(3*2^(k/2)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases l : k < 6
    · rcases (by omega : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5) with
        rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    have a := ih j (by omega)
    rw [show (j+2)/2=j/2+1 by omega,pow_succ]
    have b : 4 ≤ j := by omega
    nlinarith only [a,b,Nat.mul_le_mul b b]

theorem label_cost (p : 0 < B) : (3*2^(B.log2/2))^20 ≤ 3^20*B^19 := by
  have a : (2:ℕ)^B.log2 ≤ B := (Nat.le_log2 p.ne').mp le_rfl
  rw [mul_pow,← pow_mul]
  apply Nat.mul_le_mul_left
  have b : B.log2/2 * 20 ≤ B.log2 * 19 := by omega
  apply le_trans (Nat.pow_le_pow_right (by decide) b)
  rw [pow_mul]
  exact Nat.pow_le_pow_left a _

theorem trimmed_count (p : 0 < B)
    (a : Set.InjOn (fun j => orbit shortcut j x) ↑(range t))
    (h : ∀ j < t, m ≤ orbit shortcut j x ∧ orbit shortcut j x < m+B)
    (l : Intervals.Enough (B.log2+1) k) :
    (t-k)^20 ≤ 12^20*B^19 := by
  let v := fun j => orbit shortcut j x
  have r : Set.InjOn v ↑(range (t-k)) := by
    intro i hi j hj
    exact a (mem_range.mpr ((mem_range.mp hi).trans_le (Nat.sub_le _ _)))
      (mem_range.mpr ((mem_range.mp hj).trans_le (Nat.sub_le _ _)))
  have sub : ∀ y ∈ vertices x (t-k), m ≤ y ∧ y < m+B := by
    intro y e
    obtain ⟨j,b,rfl⟩ := mem_image.mp e
    exact h j ((mem_range.mp b).trans_le (Nat.sub_le _ _))
  have f : Set.InjOn (Intervals.label k) ↑(vertices x (t-k)) := by
    intro y hy z hz eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have u := mem_range.mp hi
    have w := mem_range.mp hj
    have b : orbit shortcut k (orbit shortcut i x) = orbit shortcut k (orbit shortcut j x) :=
      (Prod.mk.inj eq).1
    rw [← shortcut_orbit_add,← shortcut_orbit_add] at b
    rw [Nat.add_right_cancel (a (mem_range.mpr (by omega : i+k<t))
      (mem_range.mpr (by omega : j+k<t)) b)]
  have q := Intervals.power p sub l
  rw [card_image_of_injOn f,vertices,card_image_of_injOn r,card_range] at q
  exact q

theorem segment_power (p : 0 < B)
    (a : Set.InjOn (fun j => orbit shortcut j x) ↑(range t))
    (h : ∀ j < t, m ≤ orbit shortcut j x ∧ orbit shortcut j x < m+B) :
    t^20 ≤ 15^20*B^19 := by
  let k := 3*2^(B.log2/2)
  have l : Intervals.Enough (B.log2+1) k := Or.inl (room_for_labels B.log2)
  have g : k^20 ≤ 3^20*B^19 := label_cost p
  have b := trimmed_count p a h l
  rcases le_total (t-k) (4*k) with r|r
  · apply (Nat.pow_le_pow_left (show t ≤ 5*k by omega) 20).trans
    rw [mul_pow,show 15 = 5*3 by rfl,mul_pow 5 3,mul_assoc]
    exact Nat.mul_le_mul_left _ g
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (4:ℕ)^20)
  have u := Nat.pow_le_pow_left (show 4*t ≤ 5*(t-k) by omega) 20
  rw [mul_pow,mul_pow] at u
  apply u.trans
  have q := Nat.mul_le_mul_left (5^20) b
  rw [← mul_assoc,← mul_pow 5 12,show 5*12 = 4*15 by rfl,mul_pow,mul_assoc] at q
  exact q

end
end ConjectureLab.Collatz.Increments
