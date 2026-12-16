module

public import ConjectureLab.CollatzSparsePositiveGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Local inequalities for the positive expansion

Use integers throughout. The common offset involving log 3 occurs
with opposite signs at infinity and 3, so it disappears exactly.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open Real HeightIncrements

noncomputable section

attribute [local instance] primeFact

variable {n d x t : ℕ}

namespace Table

variable (T : Table n d x t) (j : Profile) (fit : Fits (n:=n) (x:=x) (t:=t) j)

include fit in
theorem coeff_bound (i : Fin n) :
    log |(coeff x T.E i:ℝ)| ≤ (T.E i:ℝ)*log 2 + t * log 2 * (T.grid j).flags i := by
  have pc : 0 < (coeff x T.E i:ℝ) := by exact_mod_cast T.coeff_pos i
  rw [abs_of_pos pc]
  have flag : (T.grid j).flags i = if i.val=0 then Mode.c (.inl j) else 0 := by
    simp only [Grid.flags,grid,make,Fin.ext_iff]
  rw [flag]
  by_cases z : i.val=0
  · have h1 := mul_le_mul_of_nonneg_right fit.cost.le HeightGrid.log_two_pos.le
    rw [HeightIncrements.h,div_mul_cancel₀ _ HeightGrid.log_two_pos.ne'] at h1
    rw [coeff,ite_eq_left z,ite_eq_left z,z,T.e0,Nat.cast_zero,zero_mul,zero_add,
      Nat.cast_add,Nat.cast_one]
    linarith only [h1]
  have up : (coeff x T.E i:ℝ) ≤ 2^(T.E i) := by
    exact_mod_cast (show coeff x T.E i ≤ 2^(T.E i) by
      rw [coeff,ite_eq_right z]
      exact Nat.sub_le _ _)
  have h1 := log_le_log pc up
  rw [log_pow] at h1
  rwa [ite_eq_right z,mul_zero,add_zero]

include fit in
theorem arch (i : Fin n) :
    log |(T.Z i:ℝ)| ≤ t * log 2 * (levels (T.grid j)).arch i + oddSteps t x * log 3 := by
  have v : T.Z i = (coeff x T.E i:ℤ) * 2^(T.O i) * 3^(oddSteps t x - T.O i) := by
    simp only [Z,value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have nz : (coeff x T.E i:ℤ) ≠ 0 := by exact_mod_cast (T.coeff_pos i).ne'
  have a := mul_le_mul_of_nonneg_right (T.even_bounds j fit i).2 HeightGrid.log_two_pos.le
  have b := mul_le_mul_of_nonneg_right (T.odd_bounds j fit i).1
    (mul_nonneg (sub_nonneg.mpr gamma_range.1) HeightGrid.log_two_pos.le)
  rw [v,log_arch _ _ _ nz,Int.cast_natCast,Nat.cast_sub (T.odds i i.isLt),← gamma_log]
  simp only [levels]
  linarith only [T.coeff_bound j fit i,a,b]

include fit in
theorem at_three (i : Fin n) :
    log ‖(T.Z i : PadicAlgCl Sparse.three.val)‖ ≤
      t * log 2 * (levels (T.grid j)).threeAdic i - oddSteps t x * log 3 := by
  have h := log_local Sparse.three (T.Z i) _ (T.nondeg.coord i) (T.three i)
  rw [show (Sparse.three.val:ℝ) = 3 by norm_num [Sparse.three],
    Nat.cast_sub (T.odds i i.isLt)] at h
  have a := mul_le_mul_of_nonneg_right (T.odd_bounds j fit i).2
    (log_pos (by norm_num : (1:ℝ)<3)).le
  rw [← gamma_log] at h a ⊢
  simp only [levels]
  linarith only [h,a]

include fit in
theorem at_two (i : Fin n) :
    log ‖(row (T.grid j).first T.Z i : PadicAlgCl Sparse.two.val)‖ ≤
      t * log 2 * (levels (T.grid j)).twoAdic i := by
  by_cases z : i=(T.grid j).first
  · have dv : (Sparse.two.val:ℤ)^(oddSteps t x+T.E (n-1)) ∣
        row (T.grid j).first T.Z i := by
      rw [row,ite_eq_left z]
      exact T.sum_two
    have u := log_local Sparse.two _ _ (T.nondeg.row_ne _ _) dv
    rw [show (Sparse.two.val:ℝ)=2 by norm_num [Sparse.two],Nat.cast_add] at u
    have e : (prior i).val=n-1 := by simp [prior,z,grid,make]
    have A := (T.even_bounds j fit (prior i)).1
    rw [e] at A
    have B : (T.grid j).B i = 0 := by simp [z,grid,make,rounded,T.o0,tick]
    have odds : (t:ℝ)*(1-Mode.evenShare j) ≤ oddSteps t x := by
      have v := fit.evens
      rw [Nat.cast_sub (oddSteps_le _ _)] at v
      linarith only [v]
    simp only [levels,ite_eq_left z,B,sub_zero]
    rw [show (T.grid j).d=1-Mode.evenShare j from rfl]
    linarith only [u,mul_le_mul_of_nonneg_right A HeightGrid.log_two_pos.le,
      mul_le_mul_of_nonneg_right odds HeightGrid.log_two_pos.le]
  have nz : i.val ≠ 0 := fun h => z (Fin.ext h)
  have dv : (Sparse.two.val:ℤ)^(T.E (i-1:ℕ)+T.O i) ∣ row (T.grid j).first T.Z i := by
    rw [row,ite_eq_right z]
    exact T.two i nz
  have u := log_local Sparse.two _ _ (T.nondeg.row_ne _ _) dv
  rw [show (Sparse.two.val:ℝ)=2 by norm_num [Sparse.two],Nat.cast_add] at u
  have e : (prior i).val=i.val-1 := by simp [prior,nz]
  have A := (T.even_bounds j fit (prior i)).1
  rw [e] at A
  simp only [levels,ite_eq_right z,sub_zero]
  linarith only [u,mul_le_mul_of_nonneg_right A HeightGrid.log_two_pos.le,
    mul_le_mul_of_nonneg_right (T.odd_bounds j fit i).1 HeightGrid.log_two_pos.le]

include fit in
theorem small : Small (T.grid j).first (levels (T.grid j)).weights t T.Z :=
  (levels (T.grid j)).small _ _ (oddSteps t x * log 3) (T.valid j fit).total
    (T.arch j fit) (T.at_three j fit) (T.at_two j fit)

end Table

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
