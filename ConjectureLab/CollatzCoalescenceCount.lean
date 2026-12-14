module

public import ConjectureLab.CollatzCoalescenceSeeds

/-!
# Exact counts from finitely many ternary cells
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Fusion Finset

variable {L h p d : ℕ}

theorem cover_sum (r : Settled L h p) (l : p ≤ d) (k y : ℕ) :
    (covered L h p k d y).card =
      ∑ a ∈ seeds L h p, cell (oddSteps h a) (orbit shortcut h a) k (d-oddSteps h a) y := by
  have e : Set.MapsTo (fun x => x%2^h) (covered L h p k d y) (seeds L h p) :=
    fun _ w => (mem_filter.mp w).2
  rw [card_eq_sum_card_fiberwise e]
  refine sum_congr rfl fun a v => ?_
  rw [cover_class v (r a v) l,cylinder_card (seeds_mem.mp v).1,add_zero,mul_zero,zero_add]

/-- For any fixed odd count, one finite set of prefixes works for every
later time and every target. -/
theorem count (r : Settled L h d) (k y : ℕ) :
    (windows L (h+k) d y).card =
      ∑ a ∈ seeds L h d, cell (oddSteps h a) (orbit shortcut h a) k (d-oddSteps h a) y := by
  rw [← cover_full (le_refl d) L h k y]
  exact cover_sum r le_rfl _ _

theorem horizon_count (L k d y : ℕ) :
    (windows L (horizon d+k) d y).card =
      ∑ a ∈ seeds L (horizon d) d,
        cell (oddSteps (horizon d) a) (orbit shortcut (horizon d) a)
          k (d-oddSteps (horizon d) a) y := count (settled le_rfl L) _ _

/-- At fixed d the period needed for the cell remainder is independent
of the prefix count, including when the remaining odd count is zero. -/
theorem common_span (l : p ≤ d) : span p (d-p) = Frontier.period (d-1) := by
  rw [span,Nat.add_sub_of_le l]

theorem count_step (r : Settled L h d) (k y : ℕ) :
    let t := Frontier.period (d-1)
    3^d * (windows L (h+(k+t)) d y).card +
      ∑ a ∈ seeds L h d, 3^(d-oddSteps h a) * size k (d-oddSteps h a) y =
    3^d * (windows L (h+k) d y).card +
      ∑ a ∈ seeds L h d, 3^(d-oddSteps h a) * size (k+t) (d-oddSteps h a) y := by
  dsimp only
  rw [count r,count r,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a v => ?_
  have l := seed_count v
  have e := discrepancy_period (oddSteps h a) (orbit shortcut h a) k (d-oddSteps h a) y
  rw [common_span l,discrepancy,discrepancy,sub_eq_sub_iff_add_eq_add] at e
  have g := congrArg (fun z : ℤ => (3:ℤ)^(d-oddSteps h a)*z) e
  simp only [mul_add,← mul_assoc,← pow_add,Nat.sub_add_cancel l] at g
  exact_mod_cast g

end ConjectureLab.Collatz.Coalescence
