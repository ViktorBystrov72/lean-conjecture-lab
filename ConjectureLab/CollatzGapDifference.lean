module

public import ConjectureLab.CollatzGapTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differences of two sparse offsets below a binary gap
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Positions

variable {A n s d t k l x : ℕ}

def signs (k l : ℕ) : Fin (k+l+1) → ℚ :=
  Fin.cons 1 (Fin.append (fun _ : Fin k => 1) (fun _ : Fin l => -1))

theorem signed_sum (x : ℕ) (v : Fin k → ℕ) (w : Fin l → ℕ) :
    form (signs k l) (point x (Fin.append v w)) = (x:ℚ) + ↑(∑ i, v i) - ↑(∑ i, w i) := by
  rw [form_point,form,Fin.sum_univ_add]
  simp only [signs,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right,
    one_mul,neg_one_mul,sum_neg_distrib,Nat.cast_sum,sub_eq_add_neg,add_assoc]

theorem appended {v : Fin k → ℕ} {w : Fin l → ℕ}
    (a : ∀ i, Term s d (v i)) (b : ∀ j, Term s d (w j)) :
    ∀ i, Term s d (Fin.append v w i) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa using a i
  | right j => simpa using b j

theorem box_point {v : Fin k → ℕ} (a : ∀ i, Term s d (v i))
    (p : 0 < x) (h : x ≤ 3^d) (lo : 2*A*n ≤ s) (hi : s ≤ 4*A*n) (e : d ≤ A*n) :
    Box (6*A) n (s+2*n) (point x v) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using first_small p h lo hi e
    | succ j => simpa using (a j).small hi e
  intro i g
  cases i using Fin.cases with
  | zero => exact (g rfl).elim
  | succ j => simpa using (a j).smooth

/-- The only admissible multiple of 2^(s+2n) is zero. Both offsets
use at most A positions below s and ternary exponents at most d. -/
def NoGap (A n : ℕ) : Prop :=
  ∀ {s d x k l U V u v : ℕ}, 2*A*n ≤ s → s ≤ 4*A*n → d ≤ A*n →
    0 < x → x ≤ 3^d → k ≤ A → l ≤ A → Pattern s k U → Pattern s l V →
    k+u ≤ d → l+v ≤ d → High (s+2*n) ((x:ℚ) + ↑(3^u*U:ℕ) - ↑(3^v*V:ℕ)) →
    (x:ℚ) + ↑(3^u*U:ℕ) - ↑(3^v*V:ℕ) = 0

theorem no_gap (R : RationalCase) (p : 0 < A) : ∀ᶠ n : ℕ in atTop, NoGap A n := by
  have z : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (A+1), ∀ l ∈ range (A+1),
      Vanishes (6*A) n (signs k l) :=
    (range (A+1)).eventually_all.mpr fun k _ =>
      (range (A+1)).eventually_all.mpr fun l _ => vanish R (by positivity) _
  filter_upwards [z] with n out s d x k l U V u v lo hi e px hx a b c f g h w
  obtain ⟨r,rp,rs⟩ := expansion c le_rfl g
  obtain ⟨q,qp,qs⟩ := expansion f le_rfl h
  have y := out k (mem_range.mpr (Nat.lt_succ_of_le a)) l (mem_range.mpr (Nat.lt_succ_of_le b))
    _ _ (box_point (appended rp qp) px hx lo hi e)
  rw [signed_sum,rs,qs] at y
  exact y w

end
end ConjectureLab.Collatz.SparseGap
