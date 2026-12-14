module

public import ConjectureLab.CollatzCoalescenceCount

/-!
# An upper bound for intervals outside the prefix table
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset

variable {L h p k d y x : ℕ}

def missed (L h p k d y : ℕ) :=
  (windows L (h+k) d y).filter fun x => x%2^h ∉ seeds L h p

theorem partition (L h p k d y : ℕ) :
    (windows L (h+k) d y).card =
      (covered L h p k d y).card + (missed L h p k d y).card :=
  (card_filter_add_card_filter_not (fun x => x%2^h ∈ seeds L h p)).symm

theorem missed_high (w : x ∈ missed L h p k (p+(d+1)) y) :
    ∃ i ≤ L, x+i ∈ high h (h+k) (p+1) d y := by
  obtain ⟨a,b⟩ := mem_filter.mp w
  rw [seed_iff] at b
  push Not at b
  obtain ⟨i,l,e⟩ := b
  refine ⟨i,l,mem_filter.mpr ⟨?_,e⟩⟩
  rw [show p+1+d=p+(d+1) by omega]
  exact windows_mem.mp a i l

theorem missed_bound (L h p k d y : ℕ) :
    (missed L h p k (p+(d+1)) y).card ≤ (L+1)*h.choose (p+1)*size (h+k) d y := by
  classical
  let S := missed L h p k (p+(d+1)) y
  let T := high h (h+k) (p+1) d y
  have e : ∀ x ∈ S, ∃ i ≤ L, x+i ∈ T := fun _ a => missed_high a
  choose! f hf using e
  have g : S.card ≤ ((range (L+1)) ×ˢ T).card := by
    apply card_le_card_of_injOn (fun x => (f x,x+f x))
    · exact fun x w => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hf x w).1),
        (hf x w).2⟩
    intro x _ z _ u
    obtain ⟨a,b⟩ := Prod.mk.inj u
    omega
  rw [card_product,card_range] at g
  rw [mul_assoc]
  exact g.trans (Nat.mul_le_mul_left _ (high_bound (Nat.le_add_right h k) _ _ _))

end ConjectureLab.Collatz.Coalescence
