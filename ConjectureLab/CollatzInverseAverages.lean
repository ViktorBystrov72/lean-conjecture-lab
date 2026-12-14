module

public import ConjectureLab.CollatzInverseWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite averages over inverse words

A step follows the main choice with probability 2047/2048, independently
at every vertex. All averages here are finite sums.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {n k m : ℕ}

def mass : {n : ℕ} → Word n → ℝ
  | 0, _ => 1
  | _+1, w => (if w 0 then 1/2048 else 2047/2048) * mass (Fin.tail w)

theorem mass_bounds (w : Word n) :
    0 ≤ mass w ∧ mass w ≤ ((2047:ℝ)/2048)^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    obtain ⟨pos,le⟩ := ih (Fin.tail w)
    rw [mass,pow_succ']
    exact ⟨mul_nonneg (by split <;> norm_num) pos,
      mul_le_mul (by split <;> norm_num) le pos (by norm_num)⟩

def avg (n : ℕ) (f : Word n → ℝ) := ∑ w, mass w * f w

theorem avg_zero (f : Word 0 → ℝ) : avg 0 f = f (fun _ => false) := by
  rw [avg,Fintype.sum_unique,mass,one_mul]
  exact congrArg f (Subsingleton.elim _ _)

theorem avg_next (f : Word (n+1) → ℝ) :
    avg (n+1) f = avg n (fun w =>
      (f (Fin.cons true w) + 2047*f (Fin.cons false w)) / 2048) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  unfold avg
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [e,Fin.consEquiv_apply,mass,Fin.cons_zero,Fin.tail_cons,ite_true,
    Bool.false_eq_true,ite_false]
  ring

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rw [avg_zero]
  | succ n ih => rw [avg_next,show (c+2047*c)/2048=c by ring,ih]

theorem avg_mono {f g : Word n → ℝ} (h : ∀ w, f w ≤ g w) : avg n f ≤ avg n g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (mass_bounds w).1

theorem avg_nonneg {f : Word n → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg n f :=
  (avg_const n 0).symm.le.trans (avg_mono h)

theorem avg_add (f g : Word n → ℝ) :
    avg n (fun w => f w + g w) = avg n f + avg n g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : Word n → ℝ) :
    avg n (fun w => f w - g w) = avg n f - avg n g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : Word n → ℝ) :
    avg n (fun w => c * f w) = c * avg n f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_sum {α : Type} (s : Finset α) (f : Word n → α → ℝ) :
    avg n (fun w => ∑ i ∈ s, f w i) = ∑ i ∈ s, avg n (fun w => f w i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

def walk (n : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  avg n (fun w => f (endpt w x))

def next (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (f (child true x) + 2047*f (child false x)) / 2048

theorem walk_zero (f : ℕ → ℝ) : walk 0 f = f := by
  funext x
  rw [walk,avg_zero]
  rfl

theorem walk_succ (n : ℕ) (f : ℕ → ℝ) : walk (n+1) f = walk n (next f) := by
  funext x
  rw [walk,avg_next]
  simp only [endpt,Fin.cons_zero,Fin.tail_cons,next,walk]

theorem walk_add (n r : ℕ) (f : ℕ → ℝ) : walk (n+r) f = walk n (walk r f) := by
  induction r generalizing f with
  | zero => rw [Nat.add_zero,walk_zero]
  | succ r ih => rw [← Nat.add_assoc,walk_succ,walk_succ,ih]

theorem walk_shift (n : ℕ) (f : ℕ → ℝ) : walk (n+1) f = next (walk n f) := by
  rw [Nat.add_comm,walk_add,walk_succ 0,walk_zero]

theorem walk_const (n : ℕ) (c : ℝ) (x : ℕ) : walk n (fun _ => c) x = c := avg_const _ _

theorem walk_mono {f g : ℕ → ℝ} (h : ∀ x, f x ≤ g x) (n x : ℕ) :
    walk n f x ≤ walk n g x := avg_mono fun _ => h _

theorem walk_nonneg {f : ℕ → ℝ} (h : ∀ x, 0 ≤ f x) (n x : ℕ) :
    0 ≤ walk n f x := avg_nonneg fun _ => h _

theorem walk_local {f : ℕ → ℝ} (hf : Local (k+m) f) (n : ℕ) (hk : 3 ≤ k) :
    Local (k+n+m) (walk n f) := by
  intro x j
  unfold walk avg
  apply sum_congr rfl
  intro w _
  dsimp only
  rw [show k+n+m=k+m+n by omega,(affine w x j (by omega : 3 ≤ k+m)).2,hf _ _]


/-- Averaging the next m digits commutes with propagating a rule.
Every inverse step consumes one lower digit. -/
theorem walk_cell {f : ℕ → ℝ} (hf : Local (k+m) f) (n x : ℕ) (hk : 3 ≤ k) :
    cell (k+n) m (walk n f) x = walk n (cell k m f) x := by
  simp only [cell,walk]
  rw [← avg_sum _ (fun w j => f (endpt w (x+3^(k+n)*j)))]
  congr 1
  funext w
  simp_rw [fun j => (affine w x j hk).2]
  simpa only [zero_add,cell] using cell_perm hf (endpt w x) (2^price w x) 0 (pow32 _ _)

end
end Routing
end ConjectureLab.Collatz
