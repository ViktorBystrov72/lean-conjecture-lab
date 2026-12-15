module

public import ConjectureLab.CollatzRouteEncode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total weight of the code at fixed binary widths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def price : ℝ := 1/2^169

theorem price_pos : 0 < price := by norm_num [price]

theorem price_lt : price < 1 := by norm_num [price]

def fee (m x : ℕ) (w : List Bool) := charge (m/2) (2*m) x w

theorem fee_pos (p : 128 ≤ m) (x : ℕ) (w : List Bool) : 0 < fee m x w :=
  positive_charge (by omega) _ _ _

theorem fiber_bound (p : 128 ≤ m) (l : b ≤ m) (hw : w.length = m) (d : ℕ) :
    #({x ∈ active b (2*m) | fee m x w = d}) ≤ (2^168)^d := by
  let f := fun e : List ℤ => e.take (m/2)
  let h := fun x => f (digits (2*m) x w)
  apply le_trans _ (card_image_le (f := f) |>.trans (code_bound d))
  apply card_le_card_of_injOn h
  · intro x hx
    obtain ⟨u,a,e⟩ := encode (show Slice b m (m/2) (2*m) w.length by
      rw [hw]; exact full_slice p l) x
    have t : charge (m/2) (2*m) x w = d := (mem_filter.mp hx).2
    rw [t] at a
    exact mem_image.mpr ⟨u,a,e⟩
  intro x hx y hy e
  exact recover_slice p hw (mem_active.mp (mem_filter.mp hx).1).1
    (mem_active.mp (mem_filter.mp hy).1).1 e

theorem half_sum (m : ℕ) : (∑ i ∈ range m, (1/2:ℝ)^(i+1)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (_+1),← sum_mul]
    linarith

theorem code_weight (p : 128 ≤ m) (l : b ≤ m) (hw : w.length = m) :
    (∑ x ∈ active b (2*m), price^fee m x w) ≤ 1 := by
  let index (x : ℕ) := fee m x w - 1
  have inc (x : ℕ) : index x + 1 = fee m x w := Nat.sub_add_cancel (fee_pos p _ _)
  have h (x : ℕ) (hx : x ∈ active b (2*m)) : index x ∈ range m := by
    have s := (charge_bound (w := w) (show Slice b m (m/2) (2*m) w.length by
      rw [hw]; exact full_slice p l) hx).1
    rw [hw] at s
    exact mem_range.mpr ((inc x).le.trans s)
  rw [← sum_fiberwise_of_maps_to h (fun x => price^fee m x w)]
  apply le_trans _ (half_sum m)
  apply sum_le_sum
  intro i _
  have e : {x ∈ active b (2*m) | index x = i} =
      {x ∈ active b (2*m) | fee m x w = i+1} := by
    ext x
    simp only [mem_filter,← inc x,Nat.succ.injEq]
  rw [e]
  calc
    _ = (#({x ∈ active b (2*m) | fee m x w = i+1}):ℝ)*price^(i+1) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
    _ ≤ ((2:ℝ)^168)^(i+1)*price^(i+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_bound p l hw (i+1))
        (pow_nonneg price_pos.le _)
    _ = _ := by rw [← mul_pow,show (2:ℝ)^168 * price = 1/2 by norm_num [price]]

end
end ConjectureLab.Collatz.Route
