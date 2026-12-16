module

public import ConjectureLab.CollatzSparsePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Charging exceptional lengths to distinct height levels

A crossing of a real threshold z has length between z/2 and 4096z.
The length index therefore identifies at most fourteen possible
threshold indices. Only thresholds separated by a factor of two
will be charged. No monotonicity of the trajectory is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {E : Finset ℕ} {j t D : ℕ} {R H Z : ℝ}

def bands (E : Finset ℕ) : Finset ℕ :=
  (E ×ˢ range 14).image (fun a => a.1 + a.2 - 12)

theorem bands_card (E : Finset ℕ) : (bands E).card ≤ 14 * E.card := by
  unfold bands
  apply card_image_le.trans
  rw [card_product,card_range,mul_comm]

theorem bands_hit (hit : Nat.log 2 t ∈ E) (lo : (2:ℝ)^j ≤ Z) (hi : Z < 2^(j+1))
    (first : Z < 2*(t:ℝ)) (last : (t:ℝ) ≤ 4096*Z) : j ∈ bands E := by
  have pt : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at first
    exact first.not_ge ((by positivity : (0:ℝ) ≤ 2^j).trans lo)
  have tu : (t:ℝ) < 2^(Nat.log 2 t+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  have tl : (2:ℝ)^Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 pt.ne'
  have a : (2:ℝ)^j < 2^(Nat.log 2 t+1+1) := by
    rw [pow_succ']
    exact (lo.trans_lt first).trans (mul_lt_mul_of_pos_left tu (by norm_num))
  have b : (2:ℝ)^Nat.log 2 t < 2^(12+(j+1)) := by
    rw [pow_add,show (2:ℝ)^12=4096 by norm_num]
    exact (tl.trans last).trans_lt (mul_lt_mul_of_pos_left hi (by norm_num))
  have c := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp a
  have d := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp b
  exact mem_image.mpr ⟨(Nat.log 2 t,j+12-Nat.log 2 t),
    mem_product.mpr ⟨hit,mem_range.mpr (by omega)⟩,by dsimp; omega⟩

def supply (E : Finset ℕ) (R : ℝ) : Finset ℕ :=
  (bands E).filter (fun j => R < (2:ℝ)^(j+1))

def energy (E : Finset ℕ) (R : ℝ) : ℝ := R*2^(supply E R).card

theorem supply_anti (E : Finset ℕ) (le : R ≤ H) : supply E H ⊆ supply E R := by
  intro a ha
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem,le.trans_lt lt⟩

theorem energy_low (E : Finset ℕ) (p : 0 ≤ R) : R ≤ energy E R :=
  le_mul_of_one_le_right p (one_le_pow₀ (by norm_num))

theorem energy_high (E : Finset ℕ) {N : ℕ} (size : E.card ≤ N) (p : 0 ≤ R) :
    energy E R ≤ R*2^(14*N) := by
  apply mul_le_mul_of_nonneg_left _ p
  exact pow_le_pow_right₀ (by norm_num) ((card_filter_le _ _).trans
    ((bands_card _).trans (Nat.mul_le_mul_left _ size)))

theorem release (one : 1 ≤ H) (le : R ≤ H)
    (hit : ∀ i < D, ∀ a : ℕ, (2:ℝ)^a ≤ H*2^i → H*2^i < 2^(a+1) → a ∈ bands E) :
    D + (supply E (H*2^D)).card ≤ (supply E R).card := by
  obtain ⟨a,_,lo,hi⟩ := dyadic_index (N:=0) (by simpa using one)
  have next (i : ℕ) : (2:ℝ)^(a+i) ≤ H*2^i ∧ H*2^i < 2^(a+i+1) := by
    rw [pow_add,show a+i+1=a+1+i by omega,pow_add]
    exact ⟨mul_le_mul_of_nonneg_right lo (by positivity),mul_lt_mul_of_pos_right hi (by positivity)⟩
  have old : Ico a (a+D) ⊆ supply E R := by
    intro b hb
    obtain ⟨l,u⟩ := mem_Ico.mp hb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    refine mem_filter.mpr ⟨hit i (by omega) _ (next i).1 (next i).2,?_⟩
    exact (le.trans (le_mul_of_one_le_right (zero_le_one.trans one)
      (one_le_pow₀ (by norm_num)))).trans_lt (next i).2
  have dis : Disjoint (Ico a (a+D)) (supply E (H*2^D)) := by
    apply disjoint_left.mpr
    intro b hb mem
    have upper := (mem_Ico.mp hb).2
    have lt := (mem_filter.mp mem).2
    exact lt.not_ge ((pow_le_pow_right₀ (by norm_num) upper).trans (next D).1)
  have rem : supply E (H*2^D) ⊆ supply E R :=
    supply_anti _ (le.trans (le_mul_of_one_le_right (zero_le_one.trans one)
      (one_le_pow₀ (by norm_num))))
  have h := card_le_card (union_subset old rem)
  rw [card_union_of_disjoint dis,Nat.card_Ico,Nat.add_sub_cancel_left] at h
  exact h

theorem spend (one : 1 ≤ R) (a : 1 ≤ H)
    (hit : ∀ i < D, ∀ j : ℕ, (2:ℝ)^j ≤ H*R*2^i → H*R*2^i < 2^(j+1) → j ∈ bands E) :
    energy E (H*R*2^D) ≤ H*energy E R := by
  have u := release (one_le_mul_of_one_le_of_one_le a one)
    (le_mul_of_one_le_left (zero_le_one.trans one) a) hit
  unfold energy
  rw [← mul_assoc H, mul_assoc (H*R),← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) u)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le a one))

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
