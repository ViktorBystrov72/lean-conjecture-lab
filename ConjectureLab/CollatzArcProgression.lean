module

public import ConjectureLab.CollatzArcRecovery
public import ConjectureLab.CollatzDescentDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Simultaneous bounds on first-arrival coefficients

On the progression 2^k m+b with m positive the Wiener mass is
controlled by the k parities of b. A dyadic shell of m gives a
geometrically smaller bound. No first-arrival hypothesis is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Arc

open Finset

noncomputable section

variable {x k j b n m : ℕ}

def attenuation (k b : ℕ) : ℝ := (1/6:ℝ)^oddSteps k b

theorem lift_pair (j x : ℕ) :
    attenuation (j+1) x + attenuation (j+1) (2^j+x) =
      (7/6)*attenuation j x := by
  have e : oddSteps j (2^j+x) = oddSteps j x := by simpa using oddSteps_affine j 1 x
  have f : orbit shortcut j (2^j+x) = 3^oddSteps j x + orbit shortcut j x := by
    simpa using orbit_shortcut_affine j 1 x
  have g : 3^oddSteps j x % 2 = 1 := by rw [Nat.pow_mod]; simp
  unfold attenuation
  rw [oddSteps_add j 1,oddSteps_add j 1,e,f]
  simp only [oddSteps,zero_add,pow_add]
  split <;> split <;> first | omega | (norm_num; ring)

theorem shell_price (k j b : ℕ) :
    ∑ m ∈ range (2^j), attenuation (k+j) (2^k*m+b) =
      (7/6)^j * attenuation k b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,pow_succ',mul_assoc,
      ← ih,mul_sum]
    apply sum_congr rfl
    intro m _
    rw [← Nat.add_assoc,Nat.mul_add,← pow_add,Nat.add_assoc (2^(k+j)),lift_pair]

/-- b_n in the Taylor series, including b_0=0. -/
def coefficient (n : ℕ) : ℝ := weight n / n

theorem weight_prefix (h : 2^k ≤ n) : weight n ≤ attenuation k n := by
  by_cases z : ∃ t d, Delays.Clock n t d
  · obtain ⟨t,d,c⟩ := z
    have l := (oddSteps_mono (OddBudget.length_lower c h) n).trans_eq c.path.2
    have f := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 6 by norm_num) l)
      (weight_nonneg n)).trans (weight_cap c)
    rw [attenuation,div_pow,one_pow,le_div_iff₀ (by positivity)]
    exact f
  rw [weight_miss z,attenuation]
  positivity

def row (k b m : ℕ) : ℝ :=
  if m=0 then 0 else (2:ℝ)^k * coefficient (2^k*m+b)

theorem row_nonneg (k b m : ℕ) : 0 ≤ row k b m := by
  unfold row coefficient
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (div_nonneg (weight_nonneg _) (by positivity))

theorem row_one (k b j m : ℕ) :
    row k b (2^j+m) ≤ attenuation (k+j) (2^k*m+b) / 2^j := by
  let z := 2^k*(2^j+m)+b
  have e : z = 2^(k+j)+(2^k*m+b) := by
    dsimp [z]
    rw [pow_add,Nat.mul_add,Nat.add_assoc]
  have g : 2^(k+j) ≤ z := e.symm ▸ Nat.le_add_right _ _
  have w := weight_prefix g
  have a : attenuation (k+j) z = attenuation (k+j) (2^k*m+b) := by
    unfold attenuation
    rw [e]
    congr 1
    simpa only [mul_one] using oddSteps_affine (k+j) 1 (2^k*m+b)
  rw [a] at w
  have zpos : (0:ℝ) < z := by exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos _) g
  have gz : (2:ℝ)^k * 2^j ≤ z := by rw [← pow_add]; exact_mod_cast g
  rw [row,ite_eq_right (by positivity : 2^j+m ≠ 0),coefficient]
  change (2:ℝ)^k * (weight z / z) ≤ _
  rw [← mul_div_assoc,div_le_div_iff₀ zpos (by positivity)]
  calc
    _ = weight z * ((2:ℝ)^k * 2^j) := by ring
    _ ≤ _ := mul_le_mul w gz (by positivity) ((weight_nonneg _).trans w)

theorem row_block (k b j : ℕ) :
    Descent.block (row k b) j ≤ (7/12:ℝ)^j * attenuation k b := by
  unfold Descent.block
  apply (sum_le_sum (s:=range (2^j)) (fun m _ => row_one k b j m)).trans
  rw [← sum_div,shell_price]
  rw [mul_div_right_comm,← div_pow,show (7/6/2:ℝ)=7/12 by norm_num]

theorem row_sum (k b : ℕ) : Summable (row k b) ∧
    ∑' m, row k b m ≤ (12/5)*attenuation k b := by
  have z := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 7/12)
    (by norm_num : (7:ℝ)/12 < 1)).mul_right (attenuation k b)
  have p := row_nonneg k b
  have a := Summable.of_nonneg_of_le (Descent.block_nonneg p) (row_block k b) z.summable
  refine ⟨(Descent.dyadic_iff p).mpr a,?_⟩
  have h := Descent.dyadic_bound p (row_block k b) z.summable
  rw [z.tsum_eq] at h
  norm_num [row] at h ⊢
  exact h

end
end ConjectureLab.Collatz.Arc
