module

public import ConjectureLab.CollatzPeakLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The last H entries of every chain

At most H times can be terminal for one source. Weighting by
the reciprocal source size replaces the number of sources by a
harmonic sum. This estimate makes no assumption on the targets.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

def slot (H y : ℕ) := (clock y % H, root y)

theorem slot_inj (h : ∀ y ∈ A, 0 < y ∧ ¬Continues H y) :
    Set.InjOn (slot H) ↑A := by
  intro x hx y hy e
  obtain ⟨m,t⟩ := Prod.mk.inj e
  exact terminal_inj (h _ hx).1 (h _ hy).1 (h _ hx).2 (h _ hy).2 t m

theorem slot_map (ph : 0 < H) (h : ∀ y ∈ A, 0 < y ∧ root y ≤ N) :
    Set.MapsTo (slot H) ↑A ↑(range H ×ˢ Icc 1 N) := by
  intro y hy
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ph),
    mem_Icc.mpr ⟨root_pos (h _ hy).1,(h _ hy).2⟩⟩

theorem terminal_count (ph : 0 < H) (h : ∀ y ∈ A, 0 < y ∧ ¬Continues H y)
    (low : ∀ y ∈ A, root y ≤ N) : A.card ≤ H*N := by
  have sub := slot_map ph (A := A) (fun y hy => ⟨(h _ hy).1,low y hy⟩)
  simpa [card_product,Nat.card_Icc] using card_le_card_of_injOn _ sub (slot_inj h)

theorem reciprocal_sum (N : ℕ) : ∑ n ∈ Icc 1 N, 1/(n:ℝ) ≤ 1 + Real.log N := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases e : n = 0
    · subst n; simp
    have p : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
    rw [sum_Icc_succ_top (by omega)]
    have a := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at a
    have b : (n:ℝ)/(n+1)+1/(n+1)=1 := by
      rw [← add_div,div_self (by positivity)]
    push_cast
    linarith only [ih,a,b]

theorem terminal_sum (ph : 0 < H) (h : ∀ y ∈ A, 0 < y ∧ ¬Continues H y)
    (low : ∀ y ∈ A, root y ≤ N) :
    ∑ y ∈ A, normalized y ≤ (H:ℝ)*(1 + Real.log N) := by
  have sub := slot_map ph (A := A) (fun y hy => ⟨(h _ hy).1,low y hy⟩)
  calc
    _ ≤ ∑ z ∈ range H ×ˢ Icc 1 N, 1/(z.2:ℝ) := by
      apply sum_le_sum_of_injOn (slot H) (slot_inj h)
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        exact sub hy
      · intro y hy
        exact normalized_bound (h _ hy).1
      intro z _ _
      positivity
    _ = (H:ℝ) * ∑ n ∈ Icc 1 N, 1/(n:ℝ) := by simp [sum_product]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_sum N) (by positivity)

end
end Peaks
end ConjectureLab.Collatz
