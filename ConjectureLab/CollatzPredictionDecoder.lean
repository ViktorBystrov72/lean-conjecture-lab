module

public import ConjectureLab.CollatzPredictionShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Decoding from a pulled-back prediction

Choose any low-loss word compatible with the known digits and price.
A mistake forces large loss or a nearly constant predictor on the
corresponding input block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {k m n : ℕ} {p : ℕ → ℝ} {r : ℝ}

open Classical in
def decode (k m n : ℕ) (p : ℕ → ℝ) (x : ℕ) (r : ℝ) (a z : ℕ) : ℕ :=
  if h : ∃ w : Word n, price w x = a ∧ endpt w x % 3^k = z ∧ loss k m p x w < r^2 then
    endpt h.choose x % 3^(k+1)
  else 0

def signal (k m n : ℕ) (r : ℝ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  r^2 * flag (k+n) (4*3^m*r) (walk n p) x + variance k m n p x

theorem signal_nonneg (k m n : ℕ) (r : ℝ) (p : ℕ → ℝ) (x : ℕ) :
    0 ≤ signal k m n r p x :=
  add_nonneg (mul_nonneg (sq_nonneg _) (flag_nonneg _ _ _ _)) (var_nonneg _ _ _ _ _)

theorem decode_bound (hk : 3 ≤ k) (hp : Local (k+m) p) (hr : 0 < r)
    (x : ℕ) (G : Guess) (hG : G k = decode k m n p x r) (w : Word n) :
    r^2 * (miss G k (price w x) (endpt w x) : ℝ) ≤
      r^2 * flag (k+n) (4*3^m*r) (walk n p) x + loss k m p x w := by
  have z := mul_nonneg (sq_nonneg r) (flag_nonneg (k+n) (4*3^m*r) (walk n p) x)
  have u := loss_nonneg k m p x w
  rw [miss,hG]
  split
  · simpa only [Nat.cast_zero,mul_zero] using add_nonneg z u
  next ne =>
    rw [Nat.cast_one,mul_one]
    by_cases h : loss k m p x w < r^2
    · have ex : ∃ v : Word n, price v x = price w x ∧
          endpt v x % 3^k = endpt w x % 3^k ∧ loss k m p x v < r^2 := ⟨w,rfl,rfl,h⟩
      rw [decode,dite_eq_left ex] at ne
      obtain ⟨eq,lo,hl⟩ := ex.choose_spec
      have flat := flat_of_collision hk hp hr h hl eq.symm (Eq.symm lo) ne
      rw [flag,ite_eq_left flat,mul_one]
      exact le_add_of_nonneg_right u
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_left z)

def signals (K m n : ℕ) (r : ℝ) (p : ℕ → ℝ) (x : ℕ) :=
  ∑ i ∈ range (5*n), signal (K+i) m n r (walk i p) x

theorem signals_nonneg (K m n : ℕ) (r : ℝ) (p : ℕ → ℝ) (x : ℕ) :
    0 ≤ signals K m n r p x := sum_nonneg fun _ _ => signal_nonneg _ _ _ _ _ _

theorem signal_floor :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K ≥ 3, ∃ n : ℕ, 0 < n ∧
      ∀ (m : ℕ) (r : ℝ) (p : ℕ → ℝ), 0 < r → Local (K+m) p → ∀ x : ℕ,
        r^2*(ε*n) ≤ signals K m n r p x := by
  obtain ⟨ε,he,floor⟩ := prediction_floor
  refine ⟨ε,he,fun K hK => ?_⟩
  obtain ⟨n,hn,h⟩ := floor K hK
  refine ⟨n,hn,fun m r p hr hp x => ?_⟩
  let G : Guess := fun k => decode k m n (walk (k-K) p) x r
  apply (mul_le_mul_of_nonneg_left (h x G) (sq_nonneg r)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hg : G (K+i) = decode (K+i) m n (walk i p) x r := by simp [G]
  have le := avg_mono (decode_bound (by omega) (walk_local hp i hK) hr x G hg)
  rw [avg_mul,avg_add,avg_const] at le
  exact le

end
end Routing
end ConjectureLab.Collatz
