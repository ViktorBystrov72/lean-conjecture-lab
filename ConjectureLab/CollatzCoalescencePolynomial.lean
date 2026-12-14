module

public import ConjectureLab.CollatzCoalescenceStride

/-!
# A positive binomial formula for increments of window counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset Frontier

variable {L h g p d k y a b : ℕ}

def term (s d y b : ℕ) :=
  if b < d-s then cell (s+b) 0 (period (d-1)) (d-s-b) y else 0

def coeff (L h d y b : ℕ) :=
  ∑ a ∈ seeds L h d, term (oddSteps h a) d y b

theorem cell_change {s : ℕ} (u : p ≤ s) (v : s ≤ d) (a k y : ℕ) :
    cell s a (k+period (d-1)) (d-s) y =
      cell s a k (d-s) y + ∑ b ∈ range (d-p), term s d y b * k.choose b := by
  rw [cell_stride (dvd_of_eq (common_span v)) a k y]
  apply congrArg (cell s a k (d-s) y + ·)
  calc
    _ = ∑ b ∈ range (d-s), term s d y b * k.choose b :=
      sum_congr rfl fun b z => by rw [term,ite_eq_left (mem_range.mp z)]
    _ = _ := by
      apply sum_subset (range_mono (by omega : d-s ≤ d-p))
      intro b _ w
      rw [term,ite_eq_right (mt mem_range.mpr w),zero_mul]

/-- For d = p+r the difference has r terms. Their coefficients are
independent of the shortcut time k. -/
theorem window_stride (c : Cut L g p) (f : Settled L h d) (k y : ℕ) :
    (windows L (h+k+period (d-1)) d y).card = (windows L (h+k) d y).card +
      ∑ b ∈ range (d-p), coeff L h d y b * k.choose b := by
  rw [add_assoc,count f,count f]
  simp only [coeff,sum_mul]
  rw [sum_comm (s:=range (d-p)),← sum_add_distrib]
  exact sum_congr rfl fun a z => cell_change (c.le (f a z)) (seed_count z) _ _ _

theorem top_term (c : Cut L g p) (f : Settled L h d) (e : d=p+(b+1))
    (u : ¬3 ∣ y) (z : a ∈ seeds L h d) :
    term (oddSteps h a) d y b = if oddSteps h a ≤ p then 1 else 0 := by
  have w := c.le (f a z)
  have l := seed_count z
  by_cases v : oddSteps h a ≤ p
  · rw [term,ite_eq_left (by omega),ite_eq_left v,← common_span l]
    exact cell_top (by omega) u _
  rw [term,ite_eq_right (by omega),ite_eq_right v]

theorem seeds_filter (f : Settled L h d) (l : p ≤ d) :
    ((seeds L h d).filter fun a => oddSteps h a ≤ p) = seeds L h p := by
  ext a
  rw [mem_filter]
  constructor
  · rintro ⟨z,b⟩
    exact seeds_mem.mpr ⟨(seeds_mem.mp z).1,
      fun i v => (f a z i v).2.symm.trans_le b⟩
  intro v
  exact ⟨seeds_mem.mpr ⟨(seeds_mem.mp v).1,
    fun i w => ((seeds_mem.mp v).2 i w).trans l⟩,seed_count v⟩

theorem coeff_top (c : Cut L g p) (f : Settled L h d) (e : d=p+(b+1))
    (u : ¬3 ∣ y) : coeff L h d y b = (seeds L g p).card := by
  have r : Cut L h p := by
    have w : Settled L h p := fun a v => f a (seeds_mem.mpr
      ⟨(seeds_mem.mp v).1,fun i w => ((seeds_mem.mp v).2 i w).trans (by omega)⟩)
    exact ⟨w,fun a v => le_antisymm (seed_count v) (c.le (w a v))⟩
  rw [coeff,← same_number r c,← seeds_filter f (by omega : p ≤ d),card_filter]
  exact sum_congr rfl fun _ v => top_term c f e u v

end ConjectureLab.Collatz.Coalescence
