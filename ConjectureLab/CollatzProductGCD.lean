module

public import ConjectureLab.CollatzCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Common divisors along a Collatz trajectory

Multiplying the intercept by the endpoint absorbs arbitrarily long
runs of divisions by two. Only the number of odd inputs matters.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Products
open Finset

/-- A bound for the affine remainder weighted by the endpoint. -/
theorem remainder (t : ℕ) {x : ℕ} (pos : 0 < x) :
    let y := orbit shortcut t x
    let a := oddSteps t x
    y ≤ 2 ^ a * x ∧
    ∃ c : ℕ, 2 ^ t * y = 3 ^ a * x + c ∧ (0 < a → 0 < c) ∧ c * y ≤ 6 ^ a * x := by
  induction t generalizing x with
  | zero =>
    simp only [orbit, oddSteps, pow_zero, one_mul]
    exact ⟨le_rfl, 0, by simp⟩
  | succ t ih =>
    let z := shortcut x
    let a := oddSteps t z
    let y := orbit shortcut t z
    have hz : 0 < z := shortcut_positive pos 1
    obtain ⟨(hy : y ≤ 2 ^ a * z), c, (eq : 2 ^ t * y = 3 ^ a * z + c),
      (cp : 0 < a → 0 < c), (bound : c * y ≤ 6 ^ a * z)⟩ := ih hz
    change y ≤ 2 ^ (a + if x % 2 = 0 then 0 else 1) * x ∧
      ∃ d : ℕ, 2 ^ (t+1) * y = 3 ^ (a + if x % 2 = 0 then 0 else 1) * x + d ∧
      (0 < a + (if x % 2 = 0 then 0 else 1) → 0 < d) ∧
      d * y ≤ 6 ^ (a + if x % 2 = 0 then 0 else 1) * x
    by_cases he : x % 2 = 0
    · have e : 2*z = x := by simp only [z, shortcut, ite_eq_left he]; omega
      simp only [ite_eq_left he, add_zero]
      refine ⟨hy.trans (Nat.mul_le_mul_left _ (by omega)), 2*c, ?_, ?_, ?_⟩
      · rw [pow_succ]
        linarith [congrArg (fun n => 3^a * n) e]
      · exact fun h => Nat.mul_pos (by decide) (cp h)
      · rw [← e, mul_assoc]
        linarith
    · have e : 2*z = 3*x+1 := by simp only [z, shortcut, ite_eq_right he]; omega
      have small : z ≤ 2*x := by omega
      simp only [ite_eq_right he, pow_succ]
      refine ⟨?_, 2*c + 3^a, ?_, fun _ => by positivity, ?_⟩
      · rw [mul_assoc]
        exact hy.trans (Nat.mul_le_mul_left _ small)
      · linarith [congrArg (fun n => 3^a * n) e]
      · have b : 3^a * y ≤ 6^a * z := by
          convert Nat.mul_le_mul_left (3^a) hy using 1
          rw [← mul_assoc, ← mul_pow]
          rfl
        linarith [Nat.mul_le_mul_left (6^a) small]

theorem gcd_endpoint {x : ℕ} (pos : 0 < x) {t : ℕ} (odd : 0 < oddSteps t x) :
    Nat.gcd x (orbit shortcut t x) * orbit shortcut t x ≤ 6 ^ oddSteps t x * x := by
  obtain ⟨_, c, eq, cp, bound⟩ := remainder t pos
  have hd : Nat.gcd x (orbit shortcut t x) ∣ c := by
    have b := (Nat.gcd_dvd_right x (orbit shortcut t x)).mul_left (2^t)
    rw [eq] at b
    exact (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ _).mul_left (3^oddSteps t x))).mpr b
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (cp odd) hd)).trans bound


/-- Indices refer to shortcut time. The budget counts odd inputs strictly
before each sampled value. Samples can skip arbitrary intermediate steps. -/
def Sample (n L : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∃ i, orbit shortcut i n = x ∧ x % 2 = 1 ∧ oddSteps i n ≤ L

def Separated (B : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y * min x y ≤ B * max x y

theorem gcd_later {n i j L : ℕ} (pos : 0 < n) (lt : i < j)
    (odd : orbit shortcut i n % 2 = 1) (budget : oddSteps j n ≤ L) :
    Nat.gcd (orbit shortcut i n) (orbit shortcut j n) * orbit shortcut j n ≤
      6 ^ L * orbit shortcut i n := by
  obtain ⟨t, rfl⟩ : ∃ t, j = i+(t+1) := ⟨j-i-1, by omega⟩
  rw [shortcut_orbit_add]
  rw [oddSteps_add] at budget
  have step : 0 < oddSteps (t+1) (orbit shortcut i n) := by
    simp [oddSteps, odd]
  apply (gcd_endpoint (shortcut_positive pos i) step).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem Sample.separated {n L : ℕ} {A : Finset ℕ} (s : Sample n L A) (pos : 0 < n) :
    Separated (6 ^ L) A := by
  intro x hx y hy ne
  obtain ⟨i, rfl, oi, bi⟩ := s x hx
  obtain ⟨j, rfl, oj, bj⟩ := s y hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
      ((gcd_later pos h oi bj).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
  · exact (ne rfl).elim
  · rw [Nat.gcd_comm]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      ((gcd_later pos h oj bi).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

/-- The common divisor with a product is bounded by the individual ones
even if the factors themselves share primes. -/
theorem gcd_prod_dvd (x : ℕ) (s : Finset ℕ) :
    Nat.gcd x (∏ y ∈ s, y) ∣ ∏ y ∈ s, Nat.gcd x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd x a _).trans (mul_dvd_mul_left _ ih)


theorem small_cofactor {x w y z B : ℕ} (px : 0 < x) (eq : x*w = y*z)
    (hy : Nat.gcd x y * y ≤ B*x) (hz : Nat.gcd x z * z ≤ B*x) :
    w ≤ B^2 := by
  have d : x ∣ y*z := ⟨w, eq.symm⟩
  have h : x ∣ Nat.gcd x y * Nat.gcd x z := by
    have b : Nat.gcd x (y*z) ∣ Nat.gcd x y * Nat.gcd x z := gcd_mul_dvd_mul_gcd x y z
    rwa [Nat.gcd_eq_left d] at b
  have l := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left y px)
    (Nat.gcd_pos_of_pos_left z px)) h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos px px)
  calc
    x*x*w = x*(y*z) := by rw [mul_assoc, eq]
    _ ≤ Nat.gcd x y * Nat.gcd x z * (y*z) := Nat.mul_le_mul_right _ l
    _ = Nat.gcd x y * y * (Nat.gcd x z * z) := by ring
    _ ≤ B*x * (B*x) := Nat.mul_le_mul hy hz
    _ = x*x*B^2 := by ring

private theorem first_left {n L i j k : ℕ} (pos : 0 < n) (oi : orbit shortcut i n % 2 = 1)
    (bj : oddSteps j n ≤ L) (bk : oddSteps k n ≤ L) (ij : i ≤ j) (ik : i ≤ k)
    {w : ℕ} (high : (6^L)^2 < w)
    (eq : orbit shortcut i n * w = orbit shortcut j n * orbit shortcut k n) :
    orbit shortcut i n = orbit shortcut j n ∨ orbit shortcut i n = orbit shortcut k n := by
  rcases eq_or_lt_of_le ij with rfl | ij
  · exact .inl rfl
  rcases eq_or_lt_of_le ik with rfl | ik
  · exact .inr rfl
  exact (high.not_ge (small_cofactor (shortcut_positive pos i) eq
    (gcd_later pos ij oi bj) (gcd_later pos ik oi bk))).elim

/-- Above this height a product of two sampled values determines the
unordered pair, with repetitions allowed. -/
theorem Sample.pair {n L : ℕ} {A : Finset ℕ} (s : Sample n L A) (pos : 0 < n)
    (high : ∀ x ∈ A, (6^L)^2 < x) {x w y z : ℕ} (hx : x ∈ A) (hw : w ∈ A)
    (hy : y ∈ A) (hz : z ∈ A) (eq : x*w = y*z) :
    x = y ∧ w = z ∨ x = z ∧ w = y := by
  obtain ⟨i, rfl, oi, bi⟩ := s x hx
  obtain ⟨j, rfl, oj, bj⟩ := s w hw
  obtain ⟨k, rfl, ok, bk⟩ := s y hy
  obtain ⟨l, rfl, ol, bl⟩ := s z hz
  have meet : orbit shortcut i n = orbit shortcut k n ∨
      orbit shortcut i n = orbit shortcut l n ∨
      orbit shortcut j n = orbit shortcut k n ∨ orbit shortcut j n = orbit shortcut l n := by
    rcases le_total (min i j) (min k l) with h | h
    · rcases le_total i j with hi | hi
      · rw [min_eq_left hi] at h
        exact (first_left pos oi bk bl (le_min_iff.mp h).1 (le_min_iff.mp h).2
          (high _ hw) eq).imp_right Or.inl
      · rw [min_eq_right hi] at h
        rw [mul_comm] at eq
        exact .inr (.inr (first_left pos oj bk bl (le_min_iff.mp h).1 (le_min_iff.mp h).2
          (high _ hx) eq))
    · rcases le_total k l with hk | hk
      · rw [min_eq_left hk] at h
        rcases first_left pos ok bi bj (le_min_iff.mp h).1 (le_min_iff.mp h).2
            (high _ hz) eq.symm with e | e
        · exact .inl e.symm
        · exact .inr (.inr (.inl e.symm))
      · rw [min_eq_right hk] at h
        rw [mul_comm (orbit shortcut k n)] at eq
        rcases first_left pos ol bi bj (le_min_iff.mp h).1 (le_min_iff.mp h).2
            (high _ hy) eq.symm with e | e
        · exact .inr (.inl e.symm)
        · exact .inr (.inr (.inr e.symm))
  rcases meet with e | e | e | e
  · rw [e] at eq
    exact .inl ⟨e, Nat.eq_of_mul_eq_mul_left (shortcut_positive pos k) eq⟩
  · rw [e, mul_comm (orbit shortcut k n)] at eq
    exact .inr ⟨e, Nat.eq_of_mul_eq_mul_left (shortcut_positive pos l) eq⟩
  · rw [e, mul_comm (orbit shortcut k n)] at eq
    exact .inr ⟨Nat.eq_of_mul_eq_mul_right (shortcut_positive pos k) eq, e⟩
  · rw [e] at eq
    exact .inl ⟨Nat.eq_of_mul_eq_mul_right (shortcut_positive pos l) eq, e⟩

end Products
end ConjectureLab.Collatz
