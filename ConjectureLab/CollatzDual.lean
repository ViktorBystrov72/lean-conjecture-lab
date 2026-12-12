module

public import ConjectureLab.CollatzBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Tests for a positive solution of the balance equation

The weighted sum of the residual vanishes under a balanced probability.
We can also compute its weighted average exactly in any finite
congruence quotient. Even moduli require nonuniform weights.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Dual
open Finset

/-- The odd predecessor exists on the class 2 modulo 3. -/
noncomputable def oddTerm (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 2 then 9 * b (2*(n/3)+1) else 0

noncomputable def residual (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * b n - b (2*n) - oddTerm b n

theorem oddTerm_eq (b : ℕ → ℝ) (n : ℕ) :
    oddTerm b (3*n+2) = 9 * b (2*n+1) := by
  simp only [oddTerm, show (3*n+2) % 3 = 2 by omega, show (3*n+2) / 3 = n by omega,
    ↓reduceIte]

/-- The transfer on the weights, paired with the two predecessor
terms on the test. -/
theorem transfer_pairing {f F b : ℕ → ℝ}
    (even : ∀ n, 4 * F (2*n) = f n) (odd : ∀ n, 4 * F (2*n+1) = 9 * f (3*n+2))
    (sum : Summable fun n => F n * b n) :
    HasSum (fun n => f n * (b (2*n) + oddTerm b n)) (4 * ∑' n, F n * b n) := by
  let g := fun n => F n * b n
  have he : Summable (fun i => g (2*i)) :=
    sum.comp_injective (i := fun i => 2*i) (by intro i j; dsimp; omega)
  have ho : Summable (fun i => g (2*i+1)) :=
    sum.comp_injective (i := fun i => 2*i+1) (by intro i j; dsimp; omega)
  have e : HasSum (fun n => f n * b (2*n)) (4 * ∑' n, g (2*n)) := by
    have eq : (fun n => f n * b (2*n)) = fun n => 4 * g (2*n) := by
      funext n
      change f n * b (2*n) = 4 * (F (2*n) * b (2*n))
      rw [← mul_assoc, even n]
    rw [eq]
    exact he.hasSum.mul_left _
  have o : HasSum (fun n => f n * oddTerm b n) (4 * ∑' n, g (2*n+1)) := by
    have inj : Function.Injective (fun i : ℕ => 3*i+2) := by intro i j; dsimp; omega
    have away (n : ℕ) (h : n ∉ Set.range (fun i : ℕ => 3*i+2)) : f n * oddTerm b n = 0 := by
      have ne : n % 3 ≠ 2 := fun hn => h ⟨n/3, by dsimp; omega⟩
      simp [oddTerm, ne]
    apply (inj.hasSum_iff away).mp
    have eq : ((fun n => f n * oddTerm b n) ∘ (fun i => 3*i+2)) =
        fun n => 4 * g (2*n+1) := by
      funext n
      change f (3*n+2) * oddTerm b (3*n+2) = 4 * (F (2*n+1) * b (2*n+1))
      rw [oddTerm_eq, ← mul_assoc 4, odd n]
      ring
    rw [eq]
    exact ho.hasSum.mul_left _
  have both := e.add o
  rw [← mul_add, tsum_even_add_odd he ho] at both
  simpa only [mul_add] using both

/-- A genuine solution annihilates the residual. Only integrability of
the test is needed. The test itself need not have a sign. -/
theorem pairing {f b : ℕ → ℝ} (bal : Balance 2 f)
    (sum : Summable fun n => f n * b n) :
    HasSum (fun n => f n * residual b n) 0 := by
  have sides := (balance_iff _ _).mp bal
  norm_num at sides
  have incoming := transfer_pairing (f := f) (fun n => (sides n).1) (fun n => (sides n).2) sum
  have eq := (sum.hasSum.mul_left (4 : ℝ)).sub incoming
  rw [sub_self] at eq
  convert eq using 1
  funext n
  unfold residual
  ring

theorem annihilated {f b : ℕ → ℝ} (bal : Balance 2 f)
    (sum : Summable fun n => f n * b n)
    (positive : ∀ n, 0 ≤ f n) (nonneg : ∀ n, 0 ≤ residual b n)
    (m : ℕ) (strict : 0 < residual b m) : f m = 0 := by
  have total := pairing bal sum
  by_contra ne
  have p := total.summable.tsum_pos (fun i => mul_nonneg (positive i) (nonneg i))
    m (mul_pos ((positive m).lt_of_ne (Ne.symm ne)) strict)
  exact p.ne' total.tsum_eq

/-- A test gives the same value to all members of each class. -/
def Period (q : ℕ) (b : ℕ → ℝ) : Prop := ∀ n, b (n+q) = b n

theorem Period.multiples {q : ℕ} {b : ℕ → ℝ} (h : Period q b) (n k : ℕ) :
    b (n+q*k) = b n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem Period.reduce {q : ℕ} {b : ℕ → ℝ} (h : Period q b) (n : ℕ) :
    b (n%q) = b n := by
  have d := h.multiples (n%q) (n/q)
  rwa [Nat.mod_add_div, eq_comm] at d

theorem Period.residual_period {q : ℕ} {b : ℕ → ℝ} (h : Period q b) :
    Period (3*q) (residual b) := by
  intro n
  rw [residual, residual, oddTerm, oddTerm, show (n+3*q)%3 = n%3 by omega,
    show (n+3*q)/3 = n/3+q by omega, show 2*(n+3*q) = 2*n+q*6 by omega,
    show 2*(n/3+q)+1 = (2*(n/3)+1)+q*2 by omega, Nat.mul_comm 3 q,
    h.multiples, h.multiples, h.multiples]

theorem two_part (q : ℕ) (pos : 0 < q) : ∃ r d : ℕ, d % 2 = 1 ∧ q = 2 ^ r * d := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases odd : q % 2 = 1
    · exact ⟨0, q, odd, by simp⟩
    obtain ⟨r, d, hd, hq⟩ := ih (q/2) (by omega) (by omega)
    exact ⟨r+1, d, hd, by rw [pow_succ', mul_assoc, ← hq]; omega⟩

/-- The factor 3 reflects independent odd decisions of probability 3/4. -/
noncomputable def weight (r n : ℕ) : ℝ := (3 : ℝ) ^ oddSteps r n

theorem weight_period (r d : ℕ) : Period (2 ^ r * d) (weight r) := by
  intro n
  rw [Nat.add_comm, weight, weight, oddSteps_affine]

theorem weight_lift {r d : ℕ} (odd : d % 2 = 1) (n : ℕ) :
    weight (r+1) n + weight (r+1) (n + 2 ^ r * d) = 4 * weight r n := by
  have parity : 3 ^ oddSteps r n * d % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, odd]
    simp
  rw [Nat.add_comm n, weight, weight, weight, oddSteps_add r 1, oddSteps_add r 1,
    oddSteps_affine, orbit_shortcut_affine]
  simp only [oddSteps, Nat.zero_add, pow_add]
  split <;> split <;> first | omega | (norm_num; ring)

private theorem triple_period {q : ℕ} {b : ℕ → ℝ} (h : Period q b) :
    ∑ n ∈ range (3*q), b n = 3 * ∑ n ∈ range q, b n := by
  rw [show 3*q = (q+q)+q by omega, sum_range_add, sum_range_add]
  have one (n : ℕ) : b (q+n) = b n := by rw [Nat.add_comm, h]
  have two (n : ℕ) : b (q+q+n) = b n := by rw [Nat.add_assoc, one, one]
  simp only [one, two]
  ring

private theorem sum_pairs (f : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ range (2*q), f n = ∑ i ∈ range q, (f (2*i) + f (2*i+1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

private theorem odd_contribution (r q : ℕ) (b : ℕ → ℝ) :
    ∑ n ∈ range (3*q), weight r n * oddTerm b n =
      3 * ∑ i ∈ range q, weight (r+1) (2*i+1) * b (2*i+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have w : weight (r+1) (2*q+1) = 3 * weight r (3*q+2) := by
      have eq : shortcut (2*q+1) = 3*q+2 := by simp [shortcut]; omega
      rw [weight, oddSteps, eq, weight]
      simp [pow_succ']
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, oddTerm_eq, w]
    have a : oddTerm b (3*q) = 0 := by simp [oddTerm]
    have c : oddTerm b (3*q+1) = 0 := by simp [oddTerm]
    rw [a, c]
    ring

theorem lift_period {r d q : ℕ} {b : ℕ → ℝ} (odd : d % 2 = 1)
    (part : q = 2 ^ r * d) (h : Period q b) :
    ∑ n ∈ range (2*q), weight (r+1) n * b n =
      4 * ∑ n ∈ range q, weight r n * b n := by
  rw [two_mul, sum_range_add, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm q n, h, ← add_mul, part, weight_lift odd, mul_assoc]

/-- For every test on residues, the weighted sum of the residual
vanishes over one full period. This includes signed tests. -/
theorem weighted_zero {r d q : ℕ} {b : ℕ → ℝ} (odd : d % 2 = 1)
    (part : q = 2 ^ r * d) (h : Period q b) :
    ∑ n ∈ range (3*q), weight r n * residual b n = 0 := by
  have wp : Period q (weight r) := by rw [part]; exact weight_period r d
  have p : Period q (fun n => weight r n * b n) := by
    intro n
    dsimp only
    rw [wp, h]
  have e : Period q (fun n => weight r n * b (2*n)) := by
    intro n
    dsimp only
    rw [wp, show 2*(n+q) = 2*n+q*2 by omega, h.multiples]
  have eq (i : ℕ) : weight (r+1) (2*i) = weight r i := by
    simp [weight, oddSteps, shortcut]
  have lifted := lift_period odd part h
  rw [sum_pairs, sum_add_distrib] at lifted
  simp only [eq] at lifted
  simp only [residual, mul_sub, mul_left_comm (weight _ _) 4, sum_sub_distrib,
    ← mul_sum, triple_period p, triple_period e, odd_contribution]
  linarith

theorem weight_total (r d : ℕ) :
    ∑ n ∈ range (2 ^ r * d), weight r n = 4 ^ r * (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have base (k : ℕ) : ∑ n ∈ range (2 ^ k), weight k n = 4 ^ k := by
      induction k with
      | zero => simp [weight, oddSteps]
      | succ k step =>
        have lift := lift_period (b := fun _ => 1) (q := 2 ^ k)
          (r := k) (d := 1) (by decide) (by simp) (fun _ => rfl)
        simpa only [mul_one, step, pow_succ' 2 k, pow_succ' (4 : ℝ) k] using lift
    rw [Nat.mul_succ, sum_range_add, ih]
    have shift (n : ℕ) : weight r (2 ^ r * d + n) = weight r n := by
      rw [Nat.add_comm, weight_period]
    simp only [shift, base, Nat.cast_succ]
    ring

/-- No periodic test can have a one-sided residual with a single
strict point. This holds for every modulus, without a size cutoff. -/
theorem no_periodic_strict {q : ℕ} {b : ℕ → ℝ} (pos : 0 < q)
    (h : Period q b) (sign : ∀ n, 0 ≤ residual b n) : ∀ n, residual b n = 0 := by
  obtain ⟨r, d, odd, part⟩ := two_part q pos
  have zero := (sum_eq_zero_iff_of_nonneg (s := range (3*q)) (f := fun n =>
    weight r n * residual b n) (fun n _ => mul_nonneg (by unfold weight; positivity)
      (sign n))).mp (weighted_zero odd part h)
  intro n
  have eq := zero (n%(3*q)) (mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [h.residual_period.reduce] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by unfold weight; positivity)

end Dual
end ConjectureLab.Collatz
