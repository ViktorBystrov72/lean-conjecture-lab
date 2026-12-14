module

public import ConjectureLab.CollatzCoalescenceCells

/-!
# Covering sources that spend a prescribed part of their odd count early
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset

variable {h k p q x y : ℕ}

theorem size_mono (l : h ≤ k) (q y : ℕ) : size h q y ≤ size k q y := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm h s]
  apply card_le_card_of_injOn (fun x => 2^s*x)
  · exact fun _ w => mem.mpr ((mem.mp w).pad s)
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) e

def high (h k p q y : ℕ) :=
  (fibre k (p+q) y).filter fun x => p ≤ oddSteps h x

theorem high_mem : x ∈ high h k p q y ↔ Path k (p+q) x y ∧ p ≤ oddSteps h x := by
  simp only [high,mem_filter,mem]

theorem high_step (h k p q y : ℕ) :
    (high (h+1) (k+1) (p+1) q y).card ≤
      (high h k p q y).card + (high h k (p+1) q y).card := by
  rw [← card_filter_add_card_filter_not (fun x => x%2 ≠ 0)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn shortcut
    · intro x a
      obtain ⟨w,u⟩ := mem_filter.mp a
      obtain ⟨⟨v,b⟩,e⟩ := high_mem.mp w
      rw [oddSteps,ite_eq_right u] at b e
      exact high_mem.mpr ⟨⟨v,by omega⟩,by omega⟩
    intro x a z b e
    simp only [shortcut,ite_eq_right (mem_filter.mp a).2,ite_eq_right (mem_filter.mp b).2] at e
    omega
  apply card_le_card_of_injOn shortcut
  · intro x a
    obtain ⟨w,u⟩ := mem_filter.mp a
    obtain ⟨⟨v,b⟩,e⟩ := high_mem.mp w
    rw [oddSteps,ite_eq_left (not_not.mp u),add_zero] at b e
    exact high_mem.mpr ⟨⟨v,b⟩,e⟩
  intro x a z b e
  have u := not_not.mp (mem_filter.mp a).2
  have v := not_not.mp (mem_filter.mp b).2
  simp only [shortcut,ite_eq_left u,ite_eq_left v] at e
  omega

/-- The cost of requiring p odd steps in the first h is at most a binomial factor. -/
theorem high_bound (l : h ≤ k) (p q y : ℕ) :
    (high h k p q y).card ≤ h.choose p * size k q y := by
  induction h generalizing k p with
  | zero =>
    cases p with
    | zero => simp [high,size]
    | succ p => simp [high,oddSteps]
  | succ h ih =>
    cases p with
    | zero => simp [high,size]
    | succ p =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have b := size_mono (Nat.le_succ k) q y
      rw [Nat.choose_succ_succ,add_mul]
      exact (high_step h k p q y).trans (Nat.add_le_add
        ((ih (by omega : h ≤ k) p).trans (Nat.mul_le_mul_left _ b))
        ((ih (by omega : h ≤ k) (p+1)).trans (Nat.mul_le_mul_left _ b)))

end ConjectureLab.Collatz.Coalescence
