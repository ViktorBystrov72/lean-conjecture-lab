module

public import ConjectureLab.CollatzDigitPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scoring arbitrary observations of the input

Each possible observation chooses both a lower set and a subset of
clock residues. The score subtracts the uniform prediction attached to
that observation.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
noncomputable section

variable {σ : Type*} {A B k i j X n H h m t V : ℕ}
variable {L S : σ → Test} {s r : ℕ → σ} {δ : ℝ}

def gain (L S : σ → Test) (m X x : ℕ) (c : σ) : ℝ :=
  obs (select (L c) (S c) m 0 0) x - main (L c) (S c) m X

def score (L S : σ → Test) (m X : ℕ) (s : ℕ → σ) (A B : ℕ) : ℝ :=
  ∑ i ∈ range B, gain L S m X (A+i+1) (s (A+i+1))

theorem gain_bound (L S : σ → Test) (m X x : ℕ) (c : σ) :
    |gain L S m X x c| ≤ 1 := by
  obtain ⟨a,b⟩ := main_bound (L c) (S c) m X
  unfold gain obs
  rw [abs_le]
  generalize event _ _ = p
  constructor <;> linarith only [a,b,mark_nonneg p,mark_le p]

theorem score_bound (L S : σ → Test) (m X : ℕ) (s : ℕ → σ) (A B : ℕ) :
    |score L S m X s A B| ≤ B := by
  unfold score
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun i _ => gain_bound L S m X (A+i+1) (s (A+i+1))).trans_eq (by simp)

theorem fixed_bound (x : 2^(2*h) ≤ X) (p : A+B ≤ X) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : ∀ c, Lower (L c)) (S : σ → Test) (c : σ) :
    |∑ i ∈ range B, gain L S m X (A+i+1) c| ≤ 2*X*allowance m n H h := by
  unfold gain
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  exact interval x A B p hn b hm (down c) _

theorem score_add (L S : σ → Test) (m X : ℕ) (s : ℕ → σ) (A B k : ℕ) :
    score L S m X s A (B+k) = score L S m X s A B + score L S m X s (A+B) k := by
  simp only [score,sum_range_add,Nat.add_assoc]

theorem slice (f : ℕ → ℝ) (A k B : ℕ) :
    (∑ i ∈ range (k*B), f (A+i+1)) =
      ∑ i ∈ range B, ∑ j ∈ range k, f (A+k*i+j+1) := by
  rw [group (fun i => f (A+i+1)) k B]
  simp only [Nat.add_assoc]

theorem score_slice (L S : σ → Test) (m X : ℕ) (s : ℕ → σ) (A k B : ℕ) :
    score L S m X s A (k*B) =
      ∑ i ∈ range B, score L S m X s (A+k*i) k :=
  slice (fun x => gain L S m X x (s x)) A k B

def mix (L S : σ → Test) (m X : ℕ) (r : ℕ → σ) (A k : ℕ) : ℝ :=
  ∑ j ∈ range k, ∑ i ∈ range k, gain L S m X (A+i+1) (r j)

theorem mix_bound (L S : σ → Test) (m X : ℕ) (r : ℕ → σ) (A k : ℕ) :
    |mix L S m X r A k| ≤ (k:ℝ)*k := by
  apply (abs_sum_le_sum_abs _ _).trans
  have g (j : ℕ) : |∑ i ∈ range k, gain L S m X (A+i+1) (r j)| ≤ k :=
    score_bound L S m X (fun _ => r j) A k
  exact (sum_le_sum fun j _ => g j).trans_eq (by simp)

theorem mix_slice (x : 2^(2*h) ≤ X) (p : A+k*B ≤ X) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : ∀ c, Lower (L c)) (S : σ → Test) (r : ℕ → σ) :
    |∑ i ∈ range B, mix L S m X r (A+k*i) k| ≤ k*(2*X*allowance m n H h) := by
  unfold mix
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  have g (j : ℕ) := fixed_bound x p hn b hm down S (r j)
  have u (j : ℕ) := slice (fun z => gain L S m X z (r j)) A k B
  exact (sum_le_sum fun j _ => (congrArg (fun a : ℝ => |a|) (u j).symm).trans_le (g j)).trans_eq
    (by simp)

def errorMass (t V A B : ℕ) : ℝ :=
  ∑ i ∈ range B, exception t V (A+i+1)

theorem mass_nonneg (t V A B : ℕ) : 0 ≤ errorMass t V A B :=
  sum_nonneg fun _ _ => mark_nonneg _

theorem mass_add (t V A B k : ℕ) :
    errorMass t V A (B+k) = errorMass t V A B + errorMass t V (A+B) k := by
  simp only [errorMass,sum_range_add,Nat.add_assoc]

theorem mass_slice (t V A k B : ℕ) :
    errorMass t V A (k*B) = ∑ i ∈ range B, errorMass t V (A+k*i) k :=
  slice (exception t V) A k B

end
end ConjectureLab.Collatz.ClockLaw
