module

public import ConjectureLab.CollatzJointWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One integer length for a first visit, cycles and escaping prefixes
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods Delays

variable {ι : Type*} {I : Finset ι} {X P : ι → ℕ}

def sources (S : Finset ℕ) (x : ℕ) := x * ∏ y ∈ S, y

def targets (S : Finset ℕ) (T : ℕ → ℕ) := ∏ y ∈ S, orbit shortcut (T y) y

def inputs (S : Finset ℕ) (T : ℕ → ℕ) := ∑ y ∈ S, oddSteps (T y) y

theorem error_gap (x t : ℕ) :
    errorTerm t x = log (orbit shortcut t x) + gap t (oddSteps t x) - log x := by
  rw [errorTerm,Peaks.slope,InverseMass.gain,log_div (by positivity) (by positivity),
    log_pow,log_pow,gap]
  ring

theorem gap_add (t d s j : ℕ) : gap (t+s) (d+j) = gap t d + gap s j := by
  unfold gap
  push_cast
  ring

theorem Separate.products (a : Separate S) (T : ℕ → ℕ) :
    (∑ y ∈ S, errorTerm (T y) y) =
      log (targets S T) + gap (∑ y ∈ S, T y) (inputs S T) - log ((∏ y ∈ S, y : ℕ) : ℝ) := by
  have p (y : ℕ) (g : y ∈ S) : (y:ℝ) ≠ 0 := by exact_mod_cast (a.pos g).ne'
  have q (y : ℕ) (g : y ∈ S) : (orbit shortcut (T y) y:ℝ) ≠ 0 := by
    exact_mod_cast (shortcut_positive (a.pos g) (T y)).ne'
  rw [targets,Nat.cast_prod,Nat.cast_prod,log_prod p,log_prod q]
  simp only [error_gap,gap,inputs,sum_sub_distrib,sum_add_distrib,Nat.cast_sum,sum_mul]

theorem combined_log (a : Separate S) (T : ℕ → ℕ) (I : Finset ι) (X P : ι → ℕ)
    (c : Clock x t d) :
    log (targets S T) + gap ((∑ y ∈ S, T y)+(∑ i ∈ I, P i)+t)
      (inputs S T+totalOdd I X P+d) - log (sources S x) =
      (∑ y ∈ S, errorTerm (T y) y) + gap (∑ i ∈ I, P i) (totalOdd I X P) + errorTerm t x := by
  have p : 0 < ∏ y ∈ S, y := prod_pos (fun _ g => a.pos g)
  have q := c.pos
  rw [a.products,sources,Nat.cast_mul,log_mul (by positivity) (by positivity),gap_add,gap_add,
    error_gap,c.path.1,c.path.2,Nat.cast_one,log_one]
  ring

theorem all_clocks (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    let A := sources S x
    let B := targets S T
    let U := inputs S T+totalOdd I X P+d
    let L := (∑ y ∈ S, T y)+(∑ i ∈ I, P i)+t
    lengthOf (A*3^U) B = L ∧ lengthOf (A*6^U) B = L+U := by
  dsimp only
  have p : 0 < sources S x := Nat.mul_pos c.pos (prod_pos fun _ g => a.pos g)
  have q : 0 < targets S T := prod_pos fun _ g => shortcut_positive (a.pos g) _
  apply ratio_clocks p q
  · rw [combined_log a T I X P c]
    exact add_nonneg (add_nonneg (sum_nonneg fun _ h => error_nonneg (a.pos h) _)
      f.nonneg) (error_nonneg c.pos t)
  rw [combined_log a T I X P c]
  exact combined_strict a T f m c

theorem first_and_cycles (f : Family I X P) (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    Nat.clog 2 (x*3^(totalOdd I X P+d)) = (∑ i ∈ I, P i)+t ∧
    Nat.clog 2 (x*6^(totalOdd I X P+d)) = (∑ i ∈ I, P i)+t+(totalOdd I X P+d) := by
  have a : Separate ∅ := ⟨by simp,by simp,by simp⟩
  have h := combined_strict a (fun _ => 0) f m c
  rw [sum_empty,zero_add,error_gap,c.path.1,c.path.2,Nat.cast_one,log_one,zero_add] at h
  have l := error_nonneg c.pos t
  rw [error_gap,c.path.1,c.path.2,Nat.cast_one,log_one,zero_add] at l
  apply clock_ceilings c.pos <;> rw [gap_add] <;> linarith only [h,l,f.nonneg]

end
end Joint
end ConjectureLab.Collatz
