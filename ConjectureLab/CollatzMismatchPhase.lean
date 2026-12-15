module

public import ConjectureLab.CollatzMismatchBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing one binary multiple below the observation budget
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- Pick the greatest normalized significand among p consecutive doublings. -/
structure Peak (x p r : ℕ) : Prop where
  index : r < p
  best : ∀ j < p, phaseOf (2^j*x) ≤ phaseOf (2^r*x)

theorem peak (x : ℕ) (a : 0 < p) : ∃ r, Peak x p r := by
  obtain ⟨r,v,g⟩ := exists_max_image (range p) (fun j => phaseOf (2^j*x))
    (nonempty_range_iff.mpr a.ne')
  exact ⟨r,mem_range.mp v,fun j b => g _ (mem_range.mpr b)⟩

theorem moved (b : 0 < y) (l : phaseOf y ≤ phaseOf x)
    {δ : ℝ} (c : 0 < δ) (e : phaseOf y + (i:ℝ)*log 3 = phaseOf x + δ + j*log 3) :
    log 3 ≤ phaseOf x + δ := by
  have t : j < i := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h)
      (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    linarith only [g,e,c,l]
  have z : (j:ℝ)+1 ≤ i := by exact_mod_cast t
  linarith only [e,(phase_bounds b).1,
    mul_le_mul_of_nonneg_right z (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]

theorem scaled (a : 0 < x) (r : ℕ) :
    phaseOf (2^r*x) + Nat.log 3 (2^r*x)*log 3 = r*log 2 + log x := by
  rw [phaseOf,sub_add_cancel,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_pow]

theorem Peak.high (f : Peak x p r) (a : 0 < x) (b : Neighbor p u q v) :
    log 3 ≤ phaseOf (2^r*x) + gap q v := by
  have g := scaled a r
  rcases lt_or_ge (r+q) p with l|l
  · apply moved (by positivity) (f.best _ l) b.good
      (i:=Nat.log 3 (2^(r+q)*x)) (j:=Nat.log 3 (2^r*x)+v)
    have d := scaled a (r+q)
    rw [Nat.cast_add] at d
    rw [gap,Nat.cast_add]
    linarith only [d,g]
  let k := r+q-p
  have t : k < p := by unfold k; have := f.index; have := b.short; omega
  apply le_trans _ (add_le_add_right (sub_le_self _ (good b.recd).le) (phaseOf (2^r*x)))
  apply moved (by positivity) (f.best k t) (sub_pos.mpr b.larger)
    (i:=Nat.log 3 (2^k*x)+u) (j:=Nat.log 3 (2^r*x)+v)
  have e := scaled a k
  have z : (k:ℝ)+p = r+q := by exact_mod_cast (show k+p=r+q by unfold k; omega)
  rw [gap,gap,Nat.cast_add,Nat.cast_add]
  linarith only [e,g,congrArg (fun a : ℝ => a*log 2) z]

end
end ConjectureLab.Collatz.Mismatch
