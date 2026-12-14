module

public import ConjectureLab.CollatzQueryBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite difference equation along the doubling cycle

Averaging prefix sums inverts the difference on rows of mean zero.
All bounds use just the length of the period.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Frontier

variable {n x y L : ℕ} {f : ℕ → ℝ} {C : ℝ}

theorem Row.doubling_sum (h : Row (n+1) f) (u : ¬3 ∣ y) :
    ∑ i ∈ range (period n), f (2^i*y) = ∑ i ∈ range (3^(n+1)), f i := by
  let P := fun i : ℕ => (2^i*y)%3^(n+1)
  let S := range (period n)
  let U := (range (3^(n+1))).filter fun z => ¬3 ∣ z
  have sub : U ⊆ S.image P := by
    intro z hz
    obtain ⟨l,a⟩ := mem_filter.mp hz
    obtain ⟨i,hi,e⟩ := visit n 0 u a
    rw [Nat.zero_add] at e
    exact mem_image.mpr ⟨i,mem_range.mpr hi,Eq.trans e (Nat.mod_eq_of_lt (mem_range.mp l))⟩
  have large : S.card ≤ U.card := by
    have lower : S.image Frontier.code ⊆ U := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_range.mpr (code_lt (mem_range.mp hi)),code_unit i⟩
    simpa only [card_image_of_injective S code_inj] using card_le_card lower
  have e : U = S.image P := eq_of_subset_of_card_le sub (card_image_le.trans large)
  have inj : Set.InjOn P S := card_image_iff.mp (le_antisymm card_image_le
    (large.trans (card_le_card sub)))
  have all : ∑ z ∈ U, f z = ∑ z ∈ range (3^(n+1)), f z := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    split
    · rfl
    · exact (h.zero z (by omega)).symm
  rw [← all,e,sum_image inj]
  exact sum_congr rfl fun i _ => h.congr (Nat.mod_mod _ _).symm

def partialSum (f : ℕ → ℝ) (y k : ℕ) : ℝ := ∑ i ∈ range k, f (2^i*y)

def primitive (L : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  (∑ k ∈ range L, partialSum f y k) / L

theorem Row.primitive (h : Row n f) (L : ℕ) : Row n (Census.primitive L f) := by
  constructor
  · intro y a
    unfold Census.primitive partialSum
    have e (i : ℕ) : f (2^i*y) = 0 := h.zero _ (dvd_mul_of_dvd_right a _)
    simp [e]
  intro x y e
  unfold Census.primitive partialSum
  exact congrArg (· / (L:ℝ)) (sum_congr rfl fun _ _ =>
    sum_congr rfl fun i _ => h.congr (e.mul_left _))

theorem partial_shift (f : ℕ → ℝ) (y k : ℕ) :
    partialSum f y k - partialSum f (2*y) k = f y - f (2^k*y) := by
  have a := sum_range_succ' (fun i => f (2^i*y)) k
  rw [sum_range_succ] at a
  simp only [pow_zero,one_mul,pow_succ,mul_assoc] at a
  unfold partialSum
  linarith only [a]

theorem primitive_diff (p : 0 < L) (e : ∑ i ∈ range L, f (2^i*y) = 0) :
    primitive L f y - primitive L f (2*y) = f y := by
  have r : (L:ℝ) ≠ 0 := by positivity
  rw [primitive,primitive,← sub_div,← sum_sub_distrib]
  simp only [partial_shift,sum_sub_distrib,e,sub_zero,sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ r

theorem primitive_bound (p : 0 < L) (a : 0 ≤ C) (b : ∀ y, |f y| ≤ C) (y : ℕ) :
    |primitive L f y| ≤ L*C := by
  have h (k : ℕ) (l : k ∈ range L) : |partialSum f y k| ≤ L*C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range k, C := sum_le_sum fun _ _ => b _
      _ = k*C := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp l).le) a
  rw [primitive,abs_div,abs_of_nonneg (show 0 ≤ (L:ℝ) by positivity),
    div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans
    (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

end
end ConjectureLab.Collatz.Census
