module

public import ConjectureLab.CollatzSparseBlocks
public import ConjectureLab.CollatzSparseSubspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The binary length threshold for a fixed number of pattern powers

Unless a short true cycle occurs, a bounded number of pattern
powers cannot cover substantially more than the binary length of
the initial integer. No cycle exception is needed for parity runs.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

theorem RationalCase.bound (S : RationalCase) (l k m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ i ≤ k, ∀ x t, 0 < x → Blocks l i x t → ¬Short l x t →
      (2^t)^m ≤ C*x^(m+1) := by
  obtain ⟨W,f⟩ := S.input.length (scale l*3^l) k m
  have := scale_pos l
  refine ⟨(2^W)^m*(scale l)^(m+1),by positivity,?_⟩
  intro i le x t px e avoid
  obtain ⟨u,a,c⟩ := e.chain px avoid
  exact (f i le _ _ _ _ _ c).trans_eq (by rw [mul_pow (scale l),mul_assoc])

theorem RationalCase.threshold (S : RationalCase) (l k m : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ i ≤ k, ∀ t, Blocks l i x t → ¬Short l x t →
      (2^t)^m ≤ x^(m+1) := by
  obtain ⟨C,pos,f⟩ := S.bound l k (2*m)
  filter_upwards [eventually_ge_atTop C] with x hi
  intro i le t e avoid
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm m 2]
  exact (f i le x t (pos.trans_le hi) e avoid).trans
    ((Nat.mul_le_mul_right _ hi).trans_eq (by ring))

theorem RationalCase.runs (S : RationalCase) (k m : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ i ≤ k, ∀ t, Blocks 1 i x t → (2^t)^m ≤ x^(m+1) := by
  filter_upwards [S.threshold 1 k m,eventually_gt_atTop 0] with x f px
  exact fun i le t e => f i le t e (single_no_short px t)

theorem RationalCase.short (S : RationalCase) (l k m : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ i ≤ k, ∀ t, Blocks l i x t → x^(m+1) < (2^t)^m →
      Short l x t := by
  filter_upwards [S.threshold l k m] with x f
  exact fun i le t e b => Classical.byContradiction (fun a => b.not_ge (f i le t e a))

end
end Sparse
end ConjectureLab.Collatz
