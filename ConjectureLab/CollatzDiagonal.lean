module

public import ConjectureLab.CollatzPartnerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPartnerBounds

/-!
# Synchronized preimages with one doubling per odd input

At depth d, dilate the original start by 2^d. The largest preimage of
the resulting target, divided by the dilation, approximates the normalized
height uniformly over all starts. Every further 96 odd inputs permit
twice as many witnesses and a fourfold reduction in their error bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

open Cover

variable {n d j y : ℕ}

/-- Height read at the odd clock. -/
noncomputable def level (d n : ℕ) : ℝ := (orbit grow d n : ℝ) / 3^d

/-- Largest normalized preimage at the same binary and odd depth. -/
noncomputable def edge (d n : ℕ) : ℝ := (rightmost d (2^d*n) : ℝ) / 2^d

theorem level_height (t n : ℕ) : level (oddSteps t n) n = height t n := by
  rw [level,restore,height]
  push_cast
  rfl

theorem level_mono (n : ℕ) : Monotone (fun d => level d n) := by
  intro d e h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [level,grow_add,pow_add]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (3:ℝ)^i * orbit grow d n ≤ orbit grow i (orbit grow d n) := by
    exact_mod_cast grow_lower (orbit grow d n) i
  linarith only [mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 3^d)]

theorem edge_mono (n : ℕ) : Monotone (fun d => edge d n) := by
  apply monotone_nat_of_le_succ
  intro d
  simp only [edge,pow_succ',mul_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  exact_mod_cast (rightmost_double d (2^d*n)).trans (rightmost_next d _)

theorem preimage_le (eq : orbit grow d (2^d*n) = orbit grow d y) :
    (y : ℝ) / 2^d ≤ level d n := by
  rw [level,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm _ ((2:ℝ)^d)]
  rw [grow_scale] at eq
  exact_mod_cast (grow_lower y d).trans_eq eq.symm

private theorem rate (d : ℕ) :
    2*2^clock d / ((2:ℝ)^d*3^d) ≤ 16*(8/9)^(d/2) := by
  have eq : ∃ i : ℕ, d = 2*i ∨ d = 2*i+1 := ⟨d/2,by omega⟩
  obtain ⟨i,rfl|rfl⟩ := eq
  · rw [show clock (2*i) = 5*i+3 by unfold clock; omega,
      show 2*i/2 = i by omega,pow_add,pow_mul,pow_mul,pow_mul,div_pow,
      show (2:ℝ)^5 = 2^2*8 by norm_num,mul_pow]
    apply le_of_eq
    field_simp
    ring
  · rw [show clock (2*i+1) = 5*i+5 by unfold clock; omega,
      show (2*i+1)/2 = i by omega,pow_add,pow_succ 2 (2*i),pow_succ 3 (2*i),
      pow_mul,pow_mul,pow_mul,div_pow,show (2:ℝ)^5 = 2^2*8 by norm_num,mul_pow]
    field_simp
    norm_num
    linarith only [show (0:ℝ) ≤ 9^i by positivity]


private theorem distance {b : ℕ}
    (le : 2^d * orbit grow d n ≤ 3^d*y + 2*2^(clock d + 6*b)) :
    level d n ≤ (y : ℝ)/2^d + 2^(6*b)*(16*(8/9)^(d/2)) := by
  have cast : (2:ℝ)^d * orbit grow d n ≤ 3^d*y + 2*2^(clock d + 6*b) := by
    exact_mod_cast le
  rw [pow_add] at cast
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (rate d) (show 0 ≤ (2:ℝ)^(6*b) by positivity)) _)
  unfold level
  field_simp
  linarith only [cast]

/-- The error decays geometrically with a constant independent of n. -/
theorem edge_bounds (pos : 0 < n) (d : ℕ) :
    edge d n ≤ level d n ∧ level d n ≤ edge d n + 16*(8/9)^(d/2) := by
  refine ⟨preimage_le (rightmost_eq _ _).symm,?_⟩
  have le := (uniform_error (Nat.mul_pos (Nat.two_pow_pos d) pos) d).2
  rw [grow_scale] at le
  simpa only [edge,Nat.mul_zero,Nat.add_zero,pow_zero,one_mul] using
    distance (b := 0) (n := n) (d := d) (y := rightmost d (2^d*n)) le

private theorem decay (budget : 96*j ≤ d) :
    (2:ℝ)^(6*j)*(16*(8/9)^(d/2)) ≤ 16/4^j := by
  have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 8/9)
    (by norm_num) (show 48*j ≤ d/2 by omega)
  rw [mul_left_comm,div_eq_mul_one_div (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^(6*j))).trans
  rw [pow_mul,pow_mul,← mul_pow,← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- A geometrically shrinking interval contains exponentially many
distinct normalized preimages of precisely the same iterate. -/
theorem many_near (pos : 0 < n) (budget : 96*j ≤ d) :
    ∃ S : Finset ℕ, S.card = 2^j ∧ ∀ y ∈ S,
      orbit grow d (2^d*n) = orbit grow d y ∧ (y : ℝ)/2^d ≤ level d n ∧
      level d n ≤ (y : ℝ)/2^d + 16/4^j := by
  obtain ⟨S,card,h⟩ := spread_error pos (by omega : j ≤ d) (by omega : 6*j ≤ d)
  refine ⟨S,card,fun y hy => ?_⟩
  obtain ⟨eq,le⟩ := h y hy
  exact ⟨eq,preimage_le eq,(distance le).trans (add_le_add_right (decay budget) _)⟩


/-- Sampling on this one diagonal preserves every upper bound,
even if the normalized heights have a finite supremum. -/
theorem edge_upper_bounds (pos : 0 < n) (B : ℝ) :
    (∀ d, edge d n ≤ B) ↔ ∀ t, height t n ≤ B := by
  constructor
  · intro bound t
    by_contra! lt
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (16 / (height t n - B))
      (show (1:ℝ) < 4 by norm_num)
    let d := 96*j + oddSteps t n
    obtain ⟨S,card,h⟩ := many_near pos (show 96*j ≤ d by unfold d; omega)
    obtain ⟨y,hy⟩ := card_pos.mp (card.symm ▸ Nat.two_pow_pos j)
    obtain ⟨eq,_,near⟩ := h y hy
    have upper : (y:ℝ)/2^d ≤ edge d n := by
      unfold edge
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_rightmost eq.symm)
        (by positivity)
    have lower : height t n ≤ level d n := by
      rw [← level_height]
      exact level_mono n (by unfold d; omega : oddSteps t n ≤ d)
    have small : (16:ℝ)/4^j < height t n - B := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ (by linarith : 0 < height t n - B)).mp hj
    linarith only [near,upper,lower,small,bound d]
  · intro h d
    obtain ⟨t,ht⟩ := odd_clock pos d
    exact (edge_bounds pos d).1.trans (by rw [← ht,level_height]; exact h t)

theorem escape_iff_edge (pos : 0 < n) :
    InjectiveOrbit n ↔ ∃ B : ℝ, ∀ d, edge d n ≤ B := by
  rw [escape_iff_bounded pos]
  exact exists_congr fun B => (common_bounds n B).trans (edge_upper_bounds pos B).symm

end Partners
end ConjectureLab.Collatz
