module

public import ConjectureLab.CollatzQueryCells

/-!
# Splitting a fibre at an intermediate time

First partition by the odd count on the prefix. Each part is a sum of
prefix counts over the possible intermediate targets. A suffix with
equally sized cells makes the sum a multiple of a binomial coefficient.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners SlopeLaw

variable {k h d b y z : ℕ}

theorem all_targets (k b : ℕ) : ∑ z ∈ range (3^b), size k b z = k.choose b := by
  have g : Set.MapsTo (orbit shortcut k) (starts b k) (range (3^b)) := by
    intro x a
    obtain ⟨l,e⟩ := mem_filter.mp a
    have v := shortcut_block_lt (show x < 2^k*1 by simpa using mem_range.mp l)
    rw [e,mul_one] at v
    exact mem_range.mpr v
  rw [← starts_count,card_eq_sum_card_fiberwise g]
  apply sum_congr rfl
  intro z a
  rw [size,source_set (mem_range.mp a)]

def via (k h b d y : ℕ) := ∑ z ∈ fibre h (d-b) y, size k b z

theorem split_at (l : b ≤ d) (k h y : ℕ) :
    ((fibre (k+h) d y).filter fun x => oddSteps k x = b).card = via k h b d y := by
  let S := (fibre (k+h) d y).filter fun x => oddSteps k x = b
  have g : Set.MapsTo (orbit shortcut k) S (fibre h (d-b) y) := by
    intro x a
    obtain ⟨l,e⟩ := mem_filter.mp a
    obtain ⟨f,w⟩ := mem.mp l
    rw [shortcut_orbit_add] at f
    rw [oddSteps_add,e] at w
    exact mem.mpr ⟨f,by omega⟩
  rw [card_eq_sum_card_fiberwise g,via]
  apply sum_congr rfl
  intro z a
  unfold size
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter]
  refine ⟨fun w => mem.mpr ⟨w.2,w.1.2⟩,fun w => ?_⟩
  have p := mem.mp w
  have q := p.join (mem.mp a)
  rw [Nat.add_sub_of_le l] at q
  exact ⟨⟨mem.mpr q,p.2⟩,p.1⟩

theorem convolution (k h d y : ℕ) :
    size (k+h) d y = ∑ b ∈ range (d+1), via k h b d y := by
  have g : Set.MapsTo (oddSteps k) (fibre (k+h) d y) (range (d+1)) := by
    intro x a
    have t := (mem.mp a).2
    rw [oddSteps_add] at t
    exact mem_range.mpr (by omega)
  rw [size,card_eq_sum_card_fiberwise g]
  exact sum_congr rfl fun _ a => split_at (Nat.le_of_lt_succ (mem_range.mp a)) _ _ _

theorem via_cells (k h b d y : ℕ) :
    via k h b d y = ∑ a ∈ range (3^b), cell b a h (d-b) y * size k b a := by
  have g (z) (_ : z ∈ fibre h (d-b) y) : z%3^b ∈ range (3^b) :=
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [via]
  calc
    _ = ∑ z ∈ fibre h (d-b) y, size k b (z%3^b) := sum_congr rfl fun z _ => size_mod _ _ _
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' (g := fun z => z%3^b) g (size k b)]
      apply sum_congr rfl
      intro a ha
      rw [cell,Nat.mod_eq_of_lt (mem_range.mp ha),sum_const,smul_eq_mul]

theorem via_binomial (l : b < d) (t : Frontier.period (d-1) ∣ h) (k y : ℕ) :
    via k h b d y = size h (d-b) y / 3^b * k.choose b := by
  have s : span b (d-b) ∣ h := by rw [span,Nat.add_sub_of_le l.le]; exact t
  have e (a) : size h (d-b) y / 3^b = cell b a h (d-b) y := by
    rw [← equal_cells (show 0 < d-b by omega) s a y,Nat.mul_div_cancel_left _ (by positivity)]
  rw [via_cells,← all_targets,mul_sum]
  exact sum_congr rfl fun a _ => by rw [e a]

end ConjectureLab.Collatz.Census
