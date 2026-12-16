module

public import ConjectureLab.CollatzQuaternionIntegral
public import ConjectureLab.CollatzDelaySpread
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reading an ordinary first-arrival date from one rational coordinate

The observation is an ordered product along a shortcut word.
The results concern decoding when that observable is supplied.
-/

@[expose] public section
namespace ConjectureLab.Collatz.QuaternionDate
open scoped Quaternion

variable {p t d x D : ℕ} {u v : ℍ[ℤ]}

/-- The word of shortcut inputs, in chronological order. -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | t+1, x => (if x%2=0 then false else true) :: bits t (shortcut x)

theorem cost_bits (t x : ℕ) :
    cost 1 2 (bits t x) = t + oddSteps t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    by_cases a : x%2=0
    · rw [bits,ite_eq_left a,cost,ih,oddSteps,ite_eq_left a]
      omega
    · rw [bits,ite_eq_right a,cost,ih,oddSteps,ite_eq_right a]
      omega

/-- Even and odd inputs record one and two ordinary steps respectively. -/
def tag (p : ℕ) (u v : ℍ[ℤ]) (t x : ℕ) : ℍ[ℚ] :=
  product (letter p 1 u) (letter p 2 v) (bits t x)

theorem Code.unit_product (h : Code p u v) (a b : ℕ) (w : List Bool) :
    Quaternion.normSq (product (letter p a u) (letter p b v) w) = 1 := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    cases i
    · rw [product,map_mul,ih,mul_one,letter_unit h.prime.pos h.normU]
    · rw [product,map_mul,ih,mul_one,letter_unit h.prime.pos h.normV]

theorem Code.den (h : Code p u v) (t x : ℕ) :
    (tag p u v t x).re.den = p^(t + oddSteps t x) := by
  rw [tag,h.product_den,cost_bits]

def decode (p : ℕ) (z : ℚ) : ℕ := Nat.log p z.den

theorem Code.read (h : Code p u v) (e : Partners.Path t d x 1) :
    decode p (tag p u v t x).re = t+d := by
  rw [decode,h.den,e.2,Nat.log_pow h.prime.one_lt]

theorem Code.first (h : Code p u v) (e : Fusion.First t d x 1) :
    Delays.Arrival x (decode p (tag p u v t x).re) := by
  rw [h.read e.1]
  exact e.2

/-- Snap to the rational grid at a supplied ordinary deadline. -/
def snap (p D : ℕ) (z : ℚ) : ℚ :=
  (round (z * (p : ℚ)^D) : ℚ) / (p : ℚ)^D

theorem snap_exact {z r : ℚ} (hp : 0 < p) (h : z.den ∣ p^D)
    (a : |r-z| * (p : ℚ)^D < 1/2) : snap p D r = z := by
  have pos : 0 < (p : ℚ)^D := pow_pos (Nat.cast_pos.mpr hp) _
  obtain ⟨k,hk⟩ := h
  have eq : z * (p : ℚ)^D = ((z.num * (k : ℤ) : ℤ) : ℚ) := by
    rw [← Nat.cast_pow,hk,Nat.cast_mul,← mul_assoc,Int.cast_mul,Int.cast_natCast]
    have nz : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
    rw [← (div_eq_iff nz).mp (Rat.num_div_den z)]
  have near : |r * (p : ℚ)^D - ((z.num * (k : ℤ) : ℤ) : ℚ)| < 1/2 := by
    rwa [← eq,← sub_mul,abs_mul,abs_of_pos pos]
  have rounded : round (r * (p : ℚ)^D) = z.num * (k : ℤ) := by
    rw [round_eq_iff,Set.mem_Ico]
    obtain ⟨l,b⟩ := abs_lt.mp near
    constructor <;> linarith only [l,b]
  rw [snap,rounded,← eq,mul_div_cancel_right₀ _ pos.ne']

/-- Finite precision is sufficient under a known upper bound on the date. -/
theorem Code.approx (h : Code p u v) (e : Fusion.First t d x 1) (m : t+d ≤ D)
    {r : ℚ} (a : |r-(tag p u v t x).re| * (p : ℚ)^D < 1/2) :
    Delays.Arrival x (decode p (snap p D r)) := by
  have f : (tag p u v t x).re.den ∣ p^D := by
    rw [h.den,e.1.2]
    exact pow_dvd_pow _ m
  rw [snap_exact h.prime.pos f a]
  exact h.first e

/-- The two norm-three integral letters. -/
def u₃ : ℍ[ℤ] := ⟨1,1,1,0⟩
def v₃ : ℍ[ℤ] := ⟨1,-1,0,1⟩

theorem ternary : Code 3 u₃ v₃ := by
  refine ⟨Nat.prime_three,by decide,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Quaternion.normSq_def',u₃,v₃]

/-- A concrete pair of rational unit quaternions with scalar denominator 3^D. -/
theorem ternary_date (e : Fusion.First t d x 1) :
    Quaternion.normSq (tag 3 u₃ v₃ t x) = 1 ∧
    (tag 3 u₃ v₃ t x).re.den = 3^(t+d) ∧
    Delays.Arrival x (decode 3 (tag 3 u₃ v₃ t x).re) :=
  ⟨ternary.unit_product _ _ _, by rw [ternary.den,e.1.2],ternary.first e⟩

end ConjectureLab.Collatz.QuaternionDate
