module

public import ConjectureLab.CollatzPartnerBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzBernstein

/-!
# Normalized partners and escape

For a fixed start n take every counted meeting of y with 2^k n. The
normalized starts y/2^k have precisely the same upper bounds as the
normalized heights of the original orbit. Even the meetings by time
5t with k = 4t suffice to test boundedness.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

variable {n t k y : ℕ}

/-- The original start plus the accumulated affine offset. -/
noncomputable def height (t n : ℕ) : ℝ :=
  2^t * (orbit shortcut t n : ℝ) / 3^oddSteps t n

theorem height_bounds (pos : 0 < n) (t : ℕ) :
    height t n ≤ adjusted t n ∧ adjusted t n ≤ 2*height t n := by
  unfold height
  rw [← Bernstein.itinerary_identity]
  exact Bernstein.itinerary_bounds pos t

theorem le_height (n t : ℕ) : (n : ℝ) ≤ height t n := by
  rw [height,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast (shortcut_envelope t n).1

theorem height_add (i j n : ℕ) :
    height (i+j) n =
      (2 : ℝ)^i / 3^oddSteps i n * height j (orbit shortcut i n) := by
  rw [height,height,shortcut_orbit_add,oddSteps_add,pow_add,pow_add]
  ring

theorem read_top (t r n : ℕ) :
    (top t r n : ℝ) ≤ 2^r * height t n ∧
    2^r * height t n < top t r n + (1 : ℝ) := by
  let a := 2^(r+t)*orbit shortcut t n
  let b := 3^oddSteps t n
  have hb : 0 < b := Nat.pow_pos (by decide)
  have eq : 2^r * height t n = (a : ℝ) / b := by
    simp only [a,b,height,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [eq,le_div_iff₀ hb',div_lt_iff₀ hb']
  constructor
  · exact_mod_cast (Nat.le_div_iff_mul_le hb).mp (le_refl (a/b))
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))

theorem Partner.upper (h : Partner t k 0 n y) :
    (y : ℝ) / 2^k ≤ height t n := by
  have p := partner_iff.mp h
  have le := (shortcut_envelope (k+0+t) y).1
  rw [p.1,p.2,Nat.add_zero,pow_add,Nat.mul_assoc,Nat.mul_comm (3^_)] at le
  rw [height,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((2 : ℝ)^k)]
  exact_mod_cast le

/-- A meeting earlier than the end of the prepended halvings can
be advanced to a time at least k. -/
theorem Together.later (h : Together (2^k*n) y) : ∃ t, Partner t k 0 n y := by
  obtain ⟨t,p⟩ := h
  refine ⟨t,?_⟩
  simpa only [Partner,Nat.add_zero,Nat.add_comm t k] using p.advance k

/-- At every positive precision the scaled partner can approach the
terminal height to within one unit at that precision. -/
theorem approximate (n t r : ℕ) :
    ∃ y : ℕ, Partner t (4*t) r n y ∧
      height t n < (y : ℝ)/2^(4*t+r) + 1/2^r := by
  have budget := Nat.mul_le_mul_left 4 (oddSteps_le t n)
  obtain ⟨y,p,eq⟩ := (greatest_top n t r budget).1
  have le := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (4*t))).mp eq.ge
  have real : (top t r n : ℝ)*2^(4*t) ≤ y := by exact_mod_cast le
  refine ⟨y,p,?_⟩
  have h := (read_top t r n).2
  have hh : (y : ℝ)/2^(4*t+r) = (y / (2 : ℝ)^(4*t))/2^r := by
    rw [pow_add]
    field_simp
  rw [hh,← add_div,lt_div_iff₀ (by positivity),mul_comm]
  linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2^(4*t))).mpr real]

/-- A single bound covers the whole family of rescaled starts if and
only if it bounds every normalized terminal height. -/
theorem common_bounds (n : ℕ) (B : ℝ) :
    (∀ k y : ℕ, Together (2^k*n) y → (y : ℝ) / 2^k ≤ B) ↔
      ∀ t, height t n ≤ B := by
  constructor
  · intro h t
    by_contra! lt
    obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1 / (height t n - B))
      (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨y,p,near⟩ := approximate n t r
    have small : (1 : ℝ)/2^r < height t n - B := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ (by linarith : 0 < height t n - B)).mp hr
    linarith [h (4*t+r) y ⟨_,p⟩]
  · intro h k y p
    obtain ⟨t,q⟩ := p.later
    exact q.upper.trans (h t)

theorem escape_iff_bounded (pos : 0 < n) :
    InjectiveOrbit n ↔ ∃ B : ℝ, ∀ k y : ℕ,
      Together (2^k*n) y → (y : ℝ) / 2^k ≤ B := by
  rw [injectiveOrbit_iff_adjusted pos]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨B,(common_bounds n B).mpr fun t => (height_bounds pos t).1.trans (h t)⟩
  · rintro ⟨B,h⟩
    have le := (common_bounds n B).mp h
    exact ⟨2*B,fun t => (height_bounds pos t).2.trans
      (mul_le_mul_of_nonneg_left (le t) (by norm_num))⟩

theorem finite_of_escape (pos : 0 < n) (inj : InjectiveOrbit n) :
    {y | Together n y}.Finite := by
  obtain ⟨B,h⟩ := (escape_iff_bounded pos).mp inj
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine (Set.finite_Iic N).subset ?_
  intro y p
  have le : (y : ℝ) ≤ B := by simpa using h 0 y (by simpa using p)
  exact_mod_cast le.trans hN.le

/-- A fixed linear schedule detects every repetition. -/
theorem repetition_iff (pos : 0 < n) :
    ¬InjectiveOrbit n ↔ ∀ M : ℕ, ∃ t y : ℕ,
      Meet (5*t) (2^(4*t)*n) y ∧ 2^(4*t)*M ≤ y := by
  constructor
  · intro rep M
    obtain ⟨t,ht⟩ := repeated_adjusted_unbounded pos rep (2*(M+1 : ℝ))
    obtain ⟨y,p,eq⟩ := (greatest_top n t 0 (Nat.mul_le_mul_left 4 (oddSteps_le t n))).1
    have h := (read_top t 0 n).2
    rw [pow_zero,one_mul] at h
    have le : M ≤ top t 0 n := by
      have a : (M : ℝ) ≤ top t 0 n := by linarith [(height_bounds pos t).2]
      exact_mod_cast a
    refine ⟨t,y,?_,?_⟩
    · simpa only [Partner,Nat.add_zero,show 4*t+t = 5*t by omega] using p
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (le.trans eq.ge)
  · intro every inj
    obtain ⟨B,h⟩ := (escape_iff_bounded pos).mp inj
    obtain ⟨M,hM⟩ := exists_nat_gt B
    obtain ⟨t,y,p,le⟩ := every M
    have r : (M : ℝ) ≤ y / (2 : ℝ)^(4*t) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact_mod_cast le
    exact hM.not_ge (r.trans (h (4*t) y ⟨_,p⟩))

end Partners
end ConjectureLab.Collatz
