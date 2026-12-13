module

public import ConjectureLab.CollatzFluxLeast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least crossing start and the exact tail maximum

If no orbit escapes, the product of the tail maximum and
the square of the least crossing start tends to one. On
escape a single fixed start keeps it strictly below one
by a uniform positive amount.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

theorem universal_lower (B : ℕ) :
    (1/(((least B:ℝ)+1)*Real.exp 1300))^2 ≤ crest B := by
  simpa using crest_below (B := B) (k := 0) (by rw [pow_zero]; exact least_pos B)

theorem least_limit (no : NoEscape) : Tendsto least atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have a := (crest_zero.mp no).eventually (gt_mem_nhds
    (show (0:ℝ) < (1/(((k:ℝ)+1)*Real.exp 1300))^2 by positivity))
  filter_upwards [a] with B l
  by_contra! e
  have b : (least B:ℝ) ≤ k := by exact_mod_cast e.le
  have q := one_div_le_one_div_of_le
    (by positivity : 0 < ((least B:ℝ)+1)*Real.exp 1300)
    (mul_le_mul_of_nonneg_right (add_le_add_left b 1) (Real.exp_pos _).le)
  exact l.not_ge ((pow_le_pow_left₀ (by positivity) q 2).trans (universal_lower B))

def ratio (B : ℕ) := (least B : ℝ)^2 * crest B

theorem ratio_upper (B : ℕ) : ratio B ≤ 1 - 1/((least B:ℝ)+1) := by
  have p := least_pos B
  refine (mul_le_mul_of_nonneg_left (crest_above B) (sq_nonneg _)).trans_eq ?_
  unfold supply
  field_simp
  ring

theorem ratio_lower (l : 32^k ≤ least B) :
    ((1-1/((32:ℝ)^k+1))/Real.exp (1300*(243/256:ℝ)^k))^2 ≤ ratio B := by
  have p := least_pos B
  have b : (32:ℝ)^k ≤ least B := by exact_mod_cast l
  have v := one_div_le_one_div_of_le (by positivity : 0 < (32:ℝ)^k+1) (add_le_add_left b 1)
  have t : 0 ≤ 1 - 1/((32:ℝ)^k+1) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (crest_below l) (sq_nonneg (least B:ℝ)))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine (div_le_div_of_nonneg_right (sub_le_sub_left v (1:ℝ))
    (Real.exp_pos _).le).trans_eq ?_
  field_simp
  ring

theorem ratio_limit : NoEscape ↔ Tendsto ratio atTop (nhds 1) := by
  constructor
  · intro no
    have f : Tendsto (fun k : ℕ =>
        ((1-1/((32:ℝ)^k+1))/Real.exp (1300*(243/256:ℝ)^k))^2) atTop (nhds 1) := by
      have a := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<32 by norm_num))
      have a' : Tendsto (fun k : ℕ => (32:ℝ)^k+1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) a
      have b := (a'.const_div_atTop (1:ℝ)).const_sub 1
      have c := ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 243/256) (by norm_num)).const_mul 1300).rexp
      simpa using (b.div c (Real.exp_pos _).ne').pow 2
    refine tendsto_order.2 ⟨?_,fun c l => Eventually.of_forall fun B => ?_⟩
    · intro b l
      obtain ⟨k,m⟩ := (f.eventually (lt_mem_nhds l)).exists
      exact ((least_limit no).eventually (eventually_ge_atTop (32^k))).mono
        fun _ h => m.trans_le (ratio_lower h)
    exact ((ratio_upper B).trans (sub_le_self _ (by positivity))).trans_lt l
  intro h x px inj
  have b : 1 ≤ 1-1/((x:ℝ)+1) := by
    apply le_of_tendsto h
    refine Eventually.of_forall fun B => ?_
    obtain ⟨i,m⟩ := (injectiveOrbit_iff_escape x).mp inj (B+1)
    have l : least B ≤ x := Above.lower ⟨px,i,m i le_rfl⟩
    exact (ratio_upper _).trans (sub_le_sub_left (one_div_le_one_div_of_le
      (by positivity) (add_le_add_left (show (least B:ℝ) ≤ x by exact_mod_cast l) 1)) _)
  exact b.not_gt (sub_lt_self _ (by positivity))

end
end Flux
end ConjectureLab.Collatz
