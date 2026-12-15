module

public import ConjectureLab.CollatzLinearRouteScaleSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable weights for all stopping lengths
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {F : ℕ → ℝ}

def layer (b n j h : ℕ) (F : ℕ → ℝ) :=
  𝔼 w ∈ flips (h+j), ∑ y ∈ active b (n+j+h), packet (n+j+h) j h F w y

theorem layer_sum (k h : ℕ) (l : b ≤ n) (q : ∀ x ∈ active b n, 0 ≤ F x) :
    (∑ j ∈ lengths k h, layer b n j h F) ≤ ceiling h * ∑ x ∈ active b n, F x := by
  simp only [layer,average_append]
  rw [← expect_sum_comm]
  apply expect_le (has_flips _)
  intro v hv
  have d := mem_flips.mp hv
  calc
    _ ≤ ∑ j ∈ lengths k h, 𝔼 u ∈ flips j,
        ∑ x ∈ active b n, ∑ e ∈ words alphabet h, chargeFor n h F v j u x e :=
      sum_le_sum fun _ hj => expect_le_expect fun _ hu =>
        packet_sum l q (mem_lengths.mp hj).1 d (mem_flips.mp hu)
    _ ≤ _ := by
      simp only [expect_sum_comm _ (active b n)]
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun x hx => alphabet_sum hx (q x hx) d k

theorem packet_bound (k : ℕ) (l : b ≤ n) (q : ∀ x ∈ active b n, 0 ≤ F x) :
    (∑ h ∈ range (k+1), ∑ j ∈ lengths k h, layer b n j h F) ≤
      ∑ x ∈ active b n, F x := by
  apply (sum_le_sum (fun h _ => layer_sum k h l q)).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sum_nonneg q) (ceiling_sum _)

end
end ConjectureLab.Collatz.LinearRoute
