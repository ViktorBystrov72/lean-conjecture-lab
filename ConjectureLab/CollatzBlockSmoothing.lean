module

public import ConjectureLab.CollatzInverseTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite smoothing of local observables

A common upper bound on complete blocks survives every iterate of
the rule and every finite average of iterates. Changing to a finite
average changes the accumulated cost by a bounded endpoint term.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {k m n T : ℕ} {A : ℝ} {f : ℕ → ℝ}

structure Ceiling (m : ℕ) (A : ℝ) (f : ℕ → ℝ) : Prop where
  loc : Local (3+m) f
  bound : ∀ x, cell 3 m f x ≤ (3:ℝ)^m*A

def smooth (T : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := total T f x / T

/-- Sum first over the higher of two consecutive digit blocks. -/
theorem cell_split (k i j : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    cell k (i+j) f x = cell k i (cell (k+i) j f) x := by
  unfold cell
  rw [pow_add,rectangle]
  simp only [pow_add,mul_add,mul_assoc,add_assoc]

theorem cell_upper (k m : ℕ) (h : ∀ x, f x ≤ A) (x : ℕ) :
    cell k m f x ≤ (3:ℝ)^m*A := by
  refine le_trans (b := ∑ _ ∈ range (3^m), A) ?_ ?_
  · exact sum_le_sum fun _ _ => h _
  simp

theorem Ceiling.advance (h : Ceiling m A f) (n : ℕ) :
    Ceiling (n+m) A (walk n f) := by
  have l := walk_local h.loc n (le_refl 3)
  rw [Nat.add_assoc] at l
  refine ⟨l,fun x => ?_⟩
  rw [cell_split,pow_add,mul_assoc]
  apply cell_upper
  intro y
  rw [walk_cell h.loc n y (le_refl 3)]
  exact (walk_mono (g := fun _ => (3:ℝ)^m*A) h.bound n y).trans_eq (walk_const _ _ _)

theorem Ceiling.use_more (h : Ceiling m A f) (le : m ≤ n) : Ceiling n A f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨h.loc.weaken (by omega),fun x => ?_⟩
  rw [cell_split]
  have eq (y : ℕ) : cell (3+m) j f y = (3:ℝ)^j*f y := by
    simp [cell,h.loc y]
  rw [cell]
  simp_rw [eq]
  rw [← mul_sum,pow_add,mul_comm _ ((3:ℝ)^j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound x) (by positivity)

theorem smooth_bounds {lo hi : ℝ} (low : ∀ x, lo ≤ f x) (high : ∀ x, f x ≤ hi)
    (ht : 0 < T) (x : ℕ) : lo ≤ smooth T f x ∧ smooth T f x ≤ hi := by
  have a := total_mono (f := fun _ => lo) low T x
  have b := total_mono (g := fun _ => hi) high T x
  rw [total_const,mul_comm] at a b
  rw [smooth,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨a,b⟩

theorem Ceiling.smooth (h : Ceiling m A f) (ht : 0 < T) :
    Ceiling (T+m) A (Routing.smooth T f) := by
  have good (t : ℕ) (a : t ∈ range T) :=
    (h.advance t).use_more (show t+m ≤ T+m by have := mem_range.mp a; omega)
  constructor
  · intro x i
    unfold Routing.smooth total
    congr 1
    exact sum_congr rfl fun t a => (good t a).loc x i
  · intro x
    unfold cell Routing.smooth total
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),sum_comm]
    refine le_trans (b := ∑ _ ∈ range T, (3:ℝ)^(T+m)*A) ?_ ?_
    · exact sum_le_sum fun t a => (good t a).bound x
    simp [mul_comm]


theorem total_smooth (N T : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    total N (smooth T f) x = (∑ t ∈ range T, total N (walk t f) x) / T := by
  unfold smooth
  simp only [div_eq_mul_inv,mul_comm _ (T:ℝ)⁻¹]
  rw [total_mul]
  exact congrArg (fun u : ℝ => (T:ℝ)⁻¹ * u) (total_sum N x (range T) (fun i => walk i f))

theorem smoothing_cost {lo hi : ℝ} (low : ∀ x, lo ≤ f x) (high : ∀ x, f x ≤ hi)
    (ht : 0 < T) (N x : ℕ) :
    total N f x ≤ total N (smooth T f) x + T*(hi-lo) := by
  have shift (t : ℕ) (a : t ∈ range T) :
      total N f x - T*(hi-lo) ≤ total N (walk t f) x := by
    have eq : total N f x + total t (walk N f) x =
        total t f x + total N (walk t f) x := by
      rw [← total_split,← total_split,Nat.add_comm N]
    have b := total_mono (g := fun _ => hi) high t x
    have c := total_mono (f := fun _ => lo) (g := walk N f)
      (fun y => (walk_const N lo y).symm.le.trans (walk_mono low N y)) t x
    rw [total_const] at b c
    have le : (t:ℝ) ≤ T := by exact_mod_cast (mem_range.mp a).le
    linarith only [eq,b,c,mul_le_mul_of_nonneg_right le
      (sub_nonneg.mpr ((low x).trans (high x)))]
  rw [total_smooth,← sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm]
  have s := sum_le_sum (s := range T) shift
  rwa [sum_const,card_range,nsmul_eq_mul] at s

end
end Routing
end ConjectureLab.Collatz
