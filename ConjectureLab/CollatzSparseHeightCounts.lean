module

public import ConjectureLab.CollatzSparseHeightProfiles
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting the possible profiled grids

Add the index to each monotone list to obtain a strictly increasing
list. A binomial estimate for each alphabet leaves at most 64^n
pairs. The remaining factor 4^n comes from the interval theorem.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset

noncomputable section

variable {n m k d : ℕ}

def lists (n m : ℕ) : Finset (Fin n → ℕ) :=
  ((range (n+m)).powersetCard n).image
    (fun I => if h : I.card=n then fun i : Fin n => I.orderEmbOfFin h i - i.val
      else fun _ => 0)

theorem lists_card (n m : ℕ) : (lists n m).card ≤ (n+m).choose n := by
  unfold lists
  exact card_image_le.trans_eq (by rw [card_powersetCard,card_range])

theorem lists_mem {f : Fin n → ℕ} (mono : Monotone f) (cap : ∀ i, f i ≤ m) :
    f ∈ lists n m := by
  let g := fun i : Fin n => f i + i.val
  have inc : StrictMono g := by
    intro i j lt
    exact Nat.add_lt_add_of_le_of_lt (mono lt.le) lt
  let I := univ.image g
  have size : I.card=n := by
    rw [show I=univ.image g from rfl,card_image_of_injective _ inc.injective,
      card_univ,Fintype.card_fin]
  have order : g = I.orderEmbOfFin size := orderEmbOfFin_unique size
    (fun i => mem_image_of_mem g (mem_univ i)) inc
  refine mem_image.mpr ⟨I,mem_powersetCard.mpr ⟨?_,size⟩,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    apply mem_range.mpr
    unfold g
    have := cap i
    omega
  rw [dite_eq_left size,← order]
  exact funext (fun i => Nat.add_sub_cancel (f i) i.val)

/-- The weighted term in the binomial theorem is at most one.
Taking a fixed positive integer power avoids fractional exponents. -/
theorem choose_rate {u v B : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ B)
    (total : u+v=1) (pos : 0 < k) (slope : k*m ≤ d*n)
    (cost : 1 ≤ u^k * v^d * B^k) :
    (((n+m).choose n : ℕ):ℝ) ≤ B^n := by
  have w : u^n*v^m*((n+m).choose n:ℝ) ≤ 1 := by
    have a : u^n * v^(n+m-n) * ((n+m).choose n:ℝ) ≤
        ∑ i ∈ range (n+m+1), u^i * v^(n+m-i) * ((n+m).choose i:ℝ) :=
      single_le_sum (s:=range (n+m+1))
        (f:=fun i => u^i * v^(n+m-i) * ((n+m).choose i:ℝ))
        (fun i _ => by positivity) (mem_range.mpr (by omega : n<n+m+1))
    rwa [← add_pow,total,one_pow,Nat.add_sub_cancel_left] at a
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<u^n*v^m)).mp
  refine w.trans ?_
  apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) pos.ne').mp
  rw [one_pow]
  have monot := pow_le_pow_of_le_one hv.le (show v ≤ 1 by linarith only [hu,total]) slope
  calc
    _ ≤ (u^k * v^d * B^k)^n := one_le_pow₀ cost
    _ = u^(k*n) * v^(d*n) * B^(k*n) := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    _ ≤ u^(k*n) * v^(k*m) * B^(k*n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left monot (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n k,mul_comm m k]

namespace Mode

def eSize (n : ℕ) : Mode → ℕ
  | .inl _ => 4*n/7
  | .inr true => 4*n/3
  | .inr false => 8*n/3

def oSize (n : ℕ) : Mode → ℕ
  | .inl _ => 15*n/2
  | .inr true => 8*n/3
  | .inr false => 4*n/3

theorem choose_main (n : ℕ) :
    (n+4*n/7).choose n * (n+15*n/2).choose n ≤ 64^n := by
  have left : (((n+4*n/7).choose n:ℕ):ℝ) ≤ (20/7:ℝ)^n :=
    choose_rate (u:=7/11) (v:=4/11) (k:=7) (d:=4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by omega) (by norm_num)
  have right : (((n+15*n/2).choose n:ℕ):ℝ) ≤ (22:ℝ)^n :=
    choose_rate (u:=2/17) (v:=15/17) (k:=2) (d:=15) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by omega) (by norm_num)
  have lr := mul_le_mul left right (Nat.cast_nonneg _) (by positivity)
  rw [← mul_pow] at lr
  exact_mod_cast lr.trans (pow_le_pow_left₀ (by positivity) (by norm_num : (20:ℝ)/7*22 ≤ 64) n)

theorem choose_suffix {a b : ℕ} (bound : a+b ≤ 4*n) :
    (n+a).choose n * (n+b).choose n ≤ 64^n := by
  have h := Nat.mul_le_mul (Nat.choose_le_two_pow (n+a) n) (Nat.choose_le_two_pow (n+b) n)
  rw [← pow_add] at h
  rw [show (64:ℕ)=2^6 by decide,← pow_mul]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

def pairs (n : ℕ) (u : Mode) :=
  lists n (eSize n u) ×ˢ lists n (oSize n u)

theorem pairs_card (u : Mode) (n : ℕ) : (pairs n u).card ≤ 64^n := by
  unfold pairs
  rw [card_product]
  apply (Nat.mul_le_mul (lists_card _ _) (lists_card _ _)).trans
  cases u with
  | inl j => exact choose_main n
  | inr p =>
    apply choose_suffix
    cases p <;> simp only [eSize,oSize] <;> omega

end Mode

end
end ConjectureLab.Collatz.Sparse.HeightGrid
