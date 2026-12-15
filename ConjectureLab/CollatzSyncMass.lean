module

public import ConjectureLab.CollatzDualPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive sums over finite binary prefixes
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

/-- A positive linear functional. No countable probability space is needed. -/
structure Mass (α : Type) where
  val : (α → ℝ) → ℝ
  plus : ∀ f g, val (fun x => f x + g x) = val f + val g
  scale : ∀ (c : ℝ) f, val (fun x => c * f x) = c * val f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → val f ≤ val g

instance {α : Type} : CoeFun (Mass α) (fun _ => (α → ℝ) → ℝ) := ⟨Mass.val⟩

variable {α β : Type}

theorem Mass.zero (M : Mass α) : M (fun _ => 0) = 0 := by
  simpa using M.scale 0 (fun _ => 0)

theorem Mass.nonneg (M : Mass α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ M f :=
  M.zero.symm.trans_le (M.mono h)

theorem Mass.minus (M : Mass α) (f g : α → ℝ) :
    M (fun x => f x - g x) = M f - M g := by
  rw [eq_sub_iff_add_eq,← M.plus]
  simp

theorem Mass.sum (M : Mass α) (I : Finset β) (f : β → α → ℝ) :
    M (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, M (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [M.zero]
  | @insert i I h ih => simp only [sum_insert h,M.plus,ih]

def Mass.map (M : Mass α) (g : α → β) : Mass β where
  val f := M (fun x => f (g x))
  plus _ _ := M.plus _ _
  scale _ _ := M.scale _ _
  mono h := M.mono fun _ => h _

def collect (I : Finset β) (f : β → Mass α) : Mass α where
  val g := ∑ i ∈ I, f i g
  plus g h := by simp only [Mass.plus,sum_add_distrib]
  scale c g := by simp only [Mass.scale,mul_sum]
  mono h := sum_le_sum fun i _ => (f i).mono h

def avg (t : ℕ) : Mass ℕ where
  val f := (∑ z ∈ range (2^t), f z) / 2^t
  plus f g := by rw [sum_add_distrib,add_div]
  scale c f := by rw [← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const (t : ℕ) (v : ℝ) : avg t (fun _ => v) = v := by
  simp only [avg,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem avg_zero (f : ℕ → ℝ) : avg 0 f = f 0 := by simp [avg]

end
end ConjectureLab.Collatz.Synchronization
