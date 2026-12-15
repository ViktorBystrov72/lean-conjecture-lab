module

public import ConjectureLab.CollatzLinearRouteParse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring the weight at the first packet
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def pay (r n : ℕ) (F : ℕ → ℝ) (w : List Bool) (y : ℕ) :=
  gain^fee r (digits n y w) * (edge n y w * F (ancestor n y w))

variable {F : ℕ → ℝ}

theorem ancestor_at (l : b ≤ n) (g : y ∈ active b t) (p : n+w.length=t) :
    ancestor t y w ∈ active b n := by
  have e := ancestor_active (w:=w) (by omega) g
  rwa [show t-w.length=n by omega] at e

theorem pay_nonneg (l : b ≤ n) (q : ∀ x ∈ active b n, 0 ≤ F x)
    (g : y ∈ active b t) (p : n+w.length=t) (r : ℕ) :
    0 ≤ pay r t F w y :=
  mul_nonneg (pow_nonneg gain_pos.le _) (mul_nonneg (edge_nonneg _ _ _)
    (q _ (ancestor_at l g p)))

theorem packet_nonneg (l : b ≤ n) (q : ∀ x ∈ active b n, 0 ≤ F x)
    (p : v.length=h+j) (y : ℕ) (g : y ∈ active b (n+j+h)) :
    0 ≤ packet (n+j+h) j h F v y := by
  unfold packet
  split
  · exact mul_nonneg (pow_nonneg gain_pos.le _) (mul_nonneg (edge_nonneg _ _ _)
      (q _ (ancestor_at l g (by omega))))
  exact le_rfl

theorem pay_split (p : 0 < r) (a : readout j=h)
    (k : t-w.length=n+j+h) (d : v.length=h+j) (F : ℕ → ℝ) (y : ℕ) :
    (if trail (digits t y (w++v))=j then pay r t F (w++v) y else 0) =
      pay (r-(h+j)) t (packet (n+j+h) j h F v) w y := by
  have m := readout_min j
  have len := (digits_length (n+j+h) (ancestor t y w) v).trans d
  unfold pay packet
  rw [digits_append,edge_append,ancestor_append,k]
  simp only [run_test (j:=j) (f:=digits (n+j+h) (ancestor t y w) v) (by omega)]
  split
  · rename_i g
    have s : size (digits (n+j+h) (ancestor t y w) v) =
        (digits (n+j+h) (ancestor t y w) v).length := by rw [size,g,a,len]
    rw [fee_append p s,g,a,len,pow_add]
    ring
  simp

end
end ConjectureLab.Collatz.LinearRoute
