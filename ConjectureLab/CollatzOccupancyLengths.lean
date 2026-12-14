module

public import ConjectureLab.CollatzOccupancyWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform decay at arbitrary widths

Enlarging an interval to the next binary width costs a
single factor of rho. The cutoff works for all translates
and all packed sets simultaneously.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Periods

theorem uniform_count (p : 0 < δ) :
    ∀ᶠ d in atTop, ∀ {U : Set ℕ} {B : ℕ} {S : Finset ℕ}, Packed U →
      ↑S ⊆ U → (∀ x ∈ S, B ≤ x ∧ x < B+d) →
      weight (Nat.log 2 d) * S.card < δ * (d:ℝ)^exponent := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (binary_count (div_pos p rate_pos))
  filter_upwards [eventually_ge_atTop (2^m)] with d l U B S f u e
  have a : 0 < d := lt_of_lt_of_le (by positivity) l
  have b : m ≤ Nat.log 2 d := (Nat.le_log_iff_pow_le (by decide) a.ne').mpr l
  have z : Inside B (Nat.log 2 d+1) S := fun x r => ⟨(e x r).1,(e x r).2.trans
    (Nat.add_lt_add_left (Nat.lt_pow_succ_log_self (by decide) d) _)⟩
  have t := h (Nat.log 2 d+1) (by omega) f u z
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (weight_mono (Nat.le_succ _))
    (Nat.cast_nonneg _)) (t.trans_le ?_)
  rw [pow_succ,mul_comm _ rate,← mul_assoc,div_mul_cancel₀ _ rate_pos.ne']
  exact mul_le_mul_of_nonneg_left (fit a) p.le

theorem segment_count (p : 0 < δ) :
    ∀ᶠ d in atTop, ∀ {B n t : ℕ},
      Set.InjOn (fun i => orbit shortcut i n) ↑(range t) →
      (∀ i < t, B ≤ orbit shortcut i n ∧ orbit shortcut i n < B+d) →
      weight (Nat.log 2 d) * t < δ * (d:ℝ)^exponent := by
  filter_upwards [uniform_count p] with d h B n t s a
  have u : ↑(vertices n t) ⊆ states n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  have r := h (B := B) (states_packed n) u (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact a i (mem_range.mp hi))
  rwa [vertices,card_image_of_injOn s,card_range] at r

end
end Occupancy
end ConjectureLab.Collatz
