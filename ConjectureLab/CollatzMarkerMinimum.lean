module

public import ConjectureLab.CollatzMarkerCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The minimum and its predecessor

All the added deletions end at the initial value or above. Hence
the minimum is attained before the closing suffix. Its predecessor
halves exactly, including the case of the last added deletion.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {x m k i p u l y : ℕ}

structure Bottom (x k m i : ℕ) : Prop where
  index : i < k
  value : orbit shortcut i x = m
  least : ∀ j ≤ k, m ≤ orbit shortcut j x

theorem Return.bottom (a : Return p u x k l y) : ∃ m i, Bottom x k m i := by
  obtain ⟨i,mem,hi⟩ := (range (k+1)).exists_min_image (fun j => orbit shortcut j x)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp mem)
  have mx : orbit shortcut i x ≤ x := hi 0 (mem_range.mpr (Nat.succ_pos _))
  have lt : i < k := lt_of_le_of_ne le fun eq => by
    rw [eq,a.segment.1] at mx
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos l)
    have := a.low
    omega
  exact ⟨_,i,lt,rfl,fun j hj => hi j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩

theorem Bottom.initial (h : Bottom x k m i) : m ≤ x := h.least 0 (Nat.zero_le _)

theorem Bottom.next (h : Bottom x k m i) : m ≤ shortcut m := by
  have le := h.least (i+1) h.index
  rwa [shortcut_orbit_add,h.value] at le

theorem Bottom.odd (h : Bottom x k m i) (px : 0 < x) : m%2 = 1 := by
  have a := h.next
  have b := shortcut_positive px i
  rw [h.value] at b
  unfold shortcut at a
  split at a <;> omega

theorem Bottom.top (h : Bottom x k m i) (a : Return p u x k l y) :
    orbit shortcut (k-i) m = y := by
  rw [← h.value,← shortcut_orbit_add,Nat.add_sub_of_le h.index.le,a.segment.1]

theorem Bottom.prev {j : ℕ} (h : Bottom x k m (j+1)) (px : 0 < x) :
    orbit shortcut j x = 2*m := by
  have e := h.value
  have hi := h.least j (by have := h.index; omega)
  have odd := h.odd px
  rw [shortcut_orbit_add] at e
  change shortcut (orbit shortcut j x) = m at e
  generalize orbit shortcut j x = z at hi e ⊢
  unfold shortcut at e
  split at e <;> omega

theorem Return.final_half (a : Return p u x k l y) :
    track x k (p-1) = 2*x := by
  have tail := a.tail
  have big : 2 ≤ 2^(l-1) := Nat.one_lt_two_pow (by omega)
  have pow : 2^l = 2^(l-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have h := a.high
  have o := a.low
  rw [pow] at h o
  rw [show p-1 = k+(l-1) by have := a.length; omega,track_last,a.segment.1]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    nlinarith only [h,big]
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    nlinarith only [o]

theorem Bottom.previous (h : Bottom x k m i) (a : Return p u x k l y) :
    ∃ j, j < p ∧ track x k j = 2*m ∧ track x k (j+1) = m := by
  have pos : 0 < p := by have := a.length; have := a.tail; omega
  cases i with
  | zero =>
    have e : x = m := h.value
    exact ⟨p-1,by omega,by rw [a.final_half,e],by
      rw [Nat.sub_add_cancel pos,a.lap.loop,track_first _ _ (Nat.zero_le _)]
      exact e⟩
  | succ j =>
    have lt := h.index
    refine ⟨j,by have := a.length; omega,?_,?_⟩
    · rw [track_first _ _ (by omega)]
      exact h.prev (by have := a.odd; omega)
    · rw [track_first _ _ lt.le]
      exact h.value


end
end Markers
end ConjectureLab.Collatz
