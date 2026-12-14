module

public import ConjectureLab.CollatzInverseAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Predicting ternary digits of inverse paths

A predictor may know the total price, the current position and every
lower digit. Record each missed digit. For any fixed price, summing a
penalty to the power of the number of mistakes over all digit strings
has a simple bound independent of the choices of the predictor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

/-- Count in rectangles, with the inner index here taken to be
the more significant group of digits. -/
theorem rectangle (f : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ range (a*b), f i =
    ∑ r ∈ range a, ∑ j ∈ range b, f (r+a*j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n := b)]
    rw [sum_add_distrib]
    simp only [Nat.add_comm (a*b)]

abbrev Guess := ℕ → ℕ → ℕ → ℕ

/-- The prediction is the whole residue including the next digit. -/
def miss (G : Guess) (k a y : ℕ) : ℕ :=
  if y % 3^(k+1) = G k a (y % 3^k) then 0 else 1

def errors (G : Guess) (K l a y : ℕ) := ∑ i ∈ range l, miss G (K+i) a y

theorem errors_local (G : Guess) (K l a y : ℕ) :
    errors G K l a (y % 3^(K+l)) = errors G K l a y := by
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [miss,miss,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : K+i+1 ≤ K+l)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : K+i ≤ K+l))]

theorem errors_add (G : Guess) (K l a y r : ℕ) :
    errors G K l a (y+3^(K+l)*r) = errors G K l a y := by
  rw [← errors_local G K l a (y+_),Nat.add_mul_mod_self_left,errors_local]

private theorem next_cost (G : Guess) (k a y : ℕ) (hy : y < 3^k)
    {u : ℝ} (le : u ≤ 1) :
    ∑ j ∈ range 3, u^miss G k a (y+3^k*j) ≤ 1+2*u := by
  have h (j : ℕ) (hj : j < 3) :
      miss G k a (y+3^k*j) =
        if y+3^k*j = G k a y then 0 else 1 := by
    have lt : y+3^k*j < 3^(k+1) := by
      rw [pow_succ]
      have h := Nat.mul_le_mul_left (3^k) (show j+1 ≤ 3 from hj)
      rw [Nat.mul_succ] at h
      omega
    rw [miss,Nat.mod_eq_of_lt lt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,h 0 (by decide),
    h 1 (by decide),h 2 (by decide)]
  have : 0 < (3:ℕ)^k := Nat.pow_pos (by decide)
  split_ifs <;> simp only [pow_zero,pow_one] <;> linarith

theorem penalized_count (G : Guess) (K l a : ℕ) {u : ℝ}
    (pos : 0 < u) (le : u ≤ 1) :
    ∑ y ∈ range (3^(K+l)), u^errors G K l a y ≤ (3:ℝ)^K * (1+2*u)^l := by
  induction l with
  | zero => simp [errors]
  | succ l ih =>
    rw [← Nat.add_assoc,pow_succ,rectangle,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro r hr
    have h (j : ℕ) :
        errors G K (l+1) a (r+3^(K+l)*j) =
        errors G K l a r + miss G (K+l) a (r+3^(K+l)*j) := by
      rw [errors,sum_range_succ,← errors_add G K l a r j]
      rfl
    simp_rw [h,pow_add u]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (next_cost G (K+l) a r (mem_range.mp hr) le)
      (by positivity)


def penalty : ℝ := 1/32768

def factor : ℝ := (2047/2048)*(1+2*penalty)^5

theorem penalty_ok : 0 < penalty ∧ penalty < 1 := by norm_num [penalty]
theorem factor_ok : 0 < factor ∧ factor < 1 := by norm_num [factor,penalty]

/-- Restrict the universal digit bound to the injective set of path
records. No assumption on the predictor or on the integer x is needed. -/
theorem word_penalty (G : Guess) (K n x : ℕ) (hk : 3 ≤ K) :
    avg n (fun w => penalty^errors G K (5*n) (price w x) (endpt w x)) ≤
      (6*(n:ℝ)+1)*3^K*factor^n := by
  let F (w : Word n) := (price w x,endpt w x % 3^(K+5*n))
  let score (z : ℕ × ℕ) := penalty^errors G K (5*n) z.1 z.2
  have pos := penalty_ok.1
  have inj : Function.Injective F := by
    intro w v eq
    exact recover x (congrArg Prod.fst eq)
      (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (by omega : 5*n+3 ≤ K+5*n))
        (show endpt w x ≡ endpt v x [MOD 3^(K+5*n)] from congrArg Prod.snd eq))
  have sub : univ.image F ⊆ range (6*n+1) ×ˢ range (3^(K+5*n)) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (price_le w x)),
      mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
  calc
    _ ≤ ((2047:ℝ)/2048)^n * ∑ z ∈ univ.image F, score z := by
      rw [sum_image inj.injOn,mul_sum]
      apply sum_le_sum
      intro w _
      dsimp only [score,F]
      rw [errors_local]
      exact mul_le_mul_of_nonneg_right (mass_bounds w).2 (by positivity)
    _ ≤ ((2047:ℝ)/2048)^n * ∑ z ∈ range (6*n+1) ×ˢ range (3^(K+5*n)), score z := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by unfold score; positivity)) (by positivity)
    _ ≤ ((2047:ℝ)/2048)^n * ∑ _ ∈ range (6*n+1),
          (3:ℝ)^K * (1+2*penalty)^(5*n) := by
      rw [sum_product]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        penalized_count G K (5*n) a pos penalty_ok.2.le) (by positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,factor,mul_pow,pow_mul]
      push_cast
      ring

end
end Routing
end ConjectureLab.Collatz
