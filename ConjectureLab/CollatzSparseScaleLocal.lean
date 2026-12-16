module

public import ConjectureLab.CollatzSparseScaleGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local inequalities with independent meshes

The upper archimedean bound uses the right end of the even cell
and the left end of the odd cell. At 2 the sum row uses the full
odd count and the previous even count. The argument also applies
to nonuniform lists with any common margins in these inequalities.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Real HeightIncrements

noncomputable section

attribute [local instance] primeFact

variable {n d x t : ℕ} {G : Grid n} {T : Table n d x t}

structure Boxes (T : Table n d x t) (G : Grid n) : Prop where
  valid : Valid G
  first : G.first.val = 0
  zero : G.B G.first = 0
  cost : h x ≤ t * G.c
  odd : (t:ℝ)*G.d ≤ oddSteps t x
  evens : ∀ i : Fin n, (t:ℝ)*G.A i ≤ T.E i ∧
    (T.E i:ℝ) ≤ t*(G.A i + G.a/n)
  odds : ∀ i : Fin n, (t:ℝ)*G.B i ≤ T.O i ∧
    (T.O i:ℝ) ≤ t*(G.B i + G.b/n)

theorem Fits.boxes {j : Profile} (fit : Fits n x t j) (T : Table n d x t) :
    Boxes T (mesh T j) := by
  refine ⟨fit.valid T,rfl,?_,fit.cost.le,?_,fit.even_bounds T,fit.odd_bounds T⟩
  · simp [mesh,grid,indices,T.o0,tick]
  have v := fit.evens
  rw [Nat.cast_sub (oddSteps_le _ _)] at v
  change (t:ℝ)*(1-Mode.evenShare j) ≤ oddSteps t x
  linarith only [v]

namespace Boxes

variable (w : Boxes T G)

include w

theorem coefficient (i : Fin n) :
    log |(coeff x T.E i:ℝ)| ≤ (T.E i:ℝ)*log 2 + t * log 2 * G.flags i := by
  have pc : 0 < (coeff x T.E i:ℝ) := by exact_mod_cast T.coeff_pos i
  rw [abs_of_pos pc,Grid.flags]
  by_cases z : i.val=0
  · have h1 := mul_le_mul_of_nonneg_right w.cost HeightGrid.log_two_pos.le
    rw [HeightIncrements.h,div_mul_cancel₀ _ HeightGrid.log_two_pos.ne'] at h1
    rw [coeff,ite_eq_left z,ite_eq_left (Fin.ext (z.trans w.first.symm)),z,T.e0,
      Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one]
    linarith only [h1]
  have up : (coeff x T.E i:ℝ) ≤ 2^(T.E i) := by
    exact_mod_cast (show coeff x T.E i ≤ 2^(T.E i) by
      rw [coeff,ite_eq_right z]
      exact Nat.sub_le _ _)
  have h1 := log_le_log pc up
  rw [log_pow] at h1
  have nz : i ≠ G.first := by rintro rfl; exact z w.first
  rwa [ite_eq_right nz,mul_zero,add_zero]

theorem arch (i : Fin n) :
    log |(T.Z i:ℝ)| ≤ t*log 2*(levels G).arch i + oddSteps t x*log 3 := by
  have v : T.Z i = (coeff x T.E i:ℤ) * 2^(T.O i) * 3^(oddSteps t x - T.O i) := by
    simp only [Table.Z,value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have nz : (coeff x T.E i:ℤ) ≠ 0 := by exact_mod_cast (T.coeff_pos i).ne'
  have a := mul_le_mul_of_nonneg_right (w.evens i).2 HeightGrid.log_two_pos.le
  have b := mul_le_mul_of_nonneg_right (w.odds i).1
    (mul_nonneg (sub_nonneg.mpr gamma_range.1) HeightGrid.log_two_pos.le)
  rw [v,log_arch _ _ _ nz,Int.cast_natCast,Nat.cast_sub (T.odds i i.isLt),← gamma_log]
  simp only [levels]
  linarith only [w.coefficient i,a,b]

theorem three (i : Fin n) :
    log ‖(T.Z i : PadicAlgCl Sparse.three.val)‖ ≤
      t*log 2*(levels G).threeAdic i - oddSteps t x*log 3 := by
  have h := log_local Sparse.three (T.Z i) _ (T.nondeg.coord i) (T.three i)
  rw [show (Sparse.three.val:ℝ) = 3 by norm_num [Sparse.three],
    Nat.cast_sub (T.odds i i.isLt)] at h
  have a := mul_le_mul_of_nonneg_right (w.odds i).2
    (log_pos (by norm_num : (1:ℝ)<3)).le
  rw [← gamma_log] at h a ⊢
  simp only [levels]
  linarith only [h,a]

theorem two (i : Fin n) :
    log ‖(row G.first T.Z i : PadicAlgCl Sparse.two.val)‖ ≤
      t*log 2*(levels G).twoAdic i := by
  by_cases z : i=G.first
  · have dv : (Sparse.two.val:ℤ)^(oddSteps t x+T.E (n-1)) ∣ row G.first T.Z i := by
      rw [row,ite_eq_left z]
      exact T.sum_two
    have u := log_local Sparse.two _ _ (T.nondeg.row_ne _ _) dv
    rw [show (Sparse.two.val:ℝ)=2 by norm_num [Sparse.two],Nat.cast_add] at u
    have e : (prior i).val=n-1 := by simp [prior,z,w.first]
    have A := (w.evens (prior i)).1
    rw [e] at A
    have B : G.B i = 0 := z ▸ w.zero
    simp only [levels,ite_eq_left z,B,sub_zero]
    linarith only [u,mul_le_mul_of_nonneg_right A HeightGrid.log_two_pos.le,
      mul_le_mul_of_nonneg_right w.odd HeightGrid.log_two_pos.le]
  have nz : i.val ≠ 0 := fun h => z (Fin.ext (h.trans w.first.symm))
  have dv : (Sparse.two.val:ℤ)^(T.E (i-1:ℕ)+T.O i) ∣ row G.first T.Z i := by
    rw [row,ite_eq_right z]
    exact T.two i nz
  have u := log_local Sparse.two _ _ (T.nondeg.row_ne _ _) dv
  rw [show (Sparse.two.val:ℝ)=2 by norm_num [Sparse.two],Nat.cast_add] at u
  have e : (prior i).val=i.val-1 := by simp [prior,nz]
  have A := (w.evens (prior i)).1
  rw [e] at A
  simp only [levels,ite_eq_right z,sub_zero]
  linarith only [u,mul_le_mul_of_nonneg_right A HeightGrid.log_two_pos.le,
    mul_le_mul_of_nonneg_right (w.odds i).1 HeightGrid.log_two_pos.le]

theorem small : Small G.first (levels G).weights t T.Z :=
  (levels G).small _ _ (oddSteps t x * log 3) w.valid.total w.arch w.three w.two

end Boxes

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
