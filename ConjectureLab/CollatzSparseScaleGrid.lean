module

public import ConjectureLab.CollatzSparseScaleProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A smaller catalog for the fixed-system interval theorem

The exponents of two and three are rounded on separate meshes.
The number of pairs of lists multiplied by the exterior factor
4^n is bounded by 357^n.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {n d t x : ℕ}

def catalog (n : ℕ) : Finset (Indices n) := lists n (19*n/27) ×ˢ lists n (49*n/5)

theorem catalog_card (n : ℕ) : (catalog n).card * 4^n ≤ 357^n := by
  unfold catalog
  rw [card_product]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (lists_card _ _) (lists_card _ _))).trans
  have left : (((n+19*n/27).choose n:ℕ):ℝ) ≤ (159/50:ℝ)^n :=
    choose_rate (u:=27/46) (v:=19/46) (k:=27) (d:=19) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by omega) (by norm_num)
  have right : (((n+49*n/5).choose n:ℕ):ℝ) ≤ (28:ℝ)^n :=
    choose_rate (u:=5/54) (v:=49/54) (k:=5) (d:=49) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by omega) (by norm_num)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul left right (Nat.cast_nonneg _)
    (by positivity)) (by positivity : (0:ℝ) ≤ 4^n)
  rw [← mul_pow,← mul_pow] at h
  exact_mod_cast h.trans (pow_le_pow_left₀ (by positivity) (by norm_num :
    (159/50:ℝ)*28*4 ≤ 357) n)

def grid (pn : 0 < n) (j : Profile) (p : Indices n) : Grid n where
  first := ⟨0,pn⟩
  A := fun i => evenMesh j * p.1 i / n
  B := fun i => oddMesh j * p.2 i / n
  a := evenMesh j
  b := oddMesh j
  c := startCost j
  d := 1 - Mode.evenShare j

def indices (T : Table n d x t) (j : Profile) : Indices n :=
  (fun i => tick n t (evenMesh j) (T.E i),fun i => tick n t (oddMesh j) (T.O i))

def mesh (T : Table n d x t) (j : Profile) : Grid n := grid T.pos j (indices T j)

structure Fits (n x t : ℕ) (j : Profile) : Prop where
  dim : 2 ≤ n
  long : 0 < t
  evens : ((t-oddSteps t x:ℕ):ℝ) ≤ t * Mode.evenShare j
  odds : (oddSteps t x:ℝ) ≤ t * Mode.oddShare j
  cost : h x < t * startCost j

namespace Fits

variable {j : Profile} (f : Fits n x t j) (T : Table n d x t)

include f in
theorem mem : indices T j ∈ catalog n := by
  have mE : Monotone (fun i : Fin n => T.E i) := by
    intro i r le
    rcases le.lt_or_eq with lt|rfl
    · exact (T.strict lt r.isLt).le
    exact le_rfl
  have mO : Monotone (fun i : Fin n => T.O i) :=
    fun _ r le => T.mono le r.isLt
  refine mem_product.mpr ⟨lists_mem ((tick_mono n t (even_pos j)).comp mE) ?_,
    lists_mem ((tick_mono n t (odd_pos j)).comp mO) ?_⟩
  · intro i
    have cap : (T.E i:ℝ) ≤ t*Mode.evenShare j :=
      le_trans (by exact_mod_cast T.evens i i.isLt) f.evens
    have le := tick_limit f.long (even_pos j) n cap
    unfold evenMesh at le
    have a : 27*(tick n t (evenMesh j) (T.E i):ℝ) ≤ 19*n := by
      unfold evenMesh
      apply (mul_le_mul_iff_right₀ (Mode.even_pos j)).mp
      linarith only [le]
    have b : 27*tick n t (evenMesh j) (T.E i) ≤ 19*n := by exact_mod_cast a
    change tick n t (evenMesh j) (T.E i) ≤ 19*n/27
    omega
  intro i
  have cap : (T.O i:ℝ) ≤ t*Mode.oddShare j :=
    le_trans (by exact_mod_cast T.odds i i.isLt) f.odds
  have le := tick_limit f.long (odd_pos j) n cap
  unfold oddMesh at le
  have a : 5*(tick n t (oddMesh j) (T.O i):ℝ) ≤ 49*n := by
    unfold oddMesh
    apply (mul_le_mul_iff_right₀ (Mode.odd_pos j)).mp
    linarith only [le]
  have b : 5*tick n t (oddMesh j) (T.O i) ≤ 49*n := by exact_mod_cast a
  change tick n t (oddMesh j) (T.O i) ≤ 49*n/5
  omega

include f in
theorem even_bounds (i : Fin n) :
    t * (mesh T j).A i ≤ T.E i ∧
      (T.E i:ℝ) ≤ t * ((mesh T j).A i + (mesh T j).a/n) :=
  tick_bounds T.pos f.long (even_pos j) _

include f in
theorem odd_bounds (i : Fin n) :
    t * (mesh T j).B i ≤ T.O i ∧
      (T.O i:ℝ) ≤ t * ((mesh T j).B i + (mesh T j).b/n) :=
  tick_bounds T.pos f.long (odd_pos j) _

include f in
theorem valid : Valid (mesh T j) := by
  have pa := even_pos j
  have pb := odd_pos j
  have pt : (0:ℝ)<t := by exact_mod_cast f.long
  refine ⟨f.dim,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [mesh,grid]
    positivity
  · intro i
    simp only [mesh,grid]
    positivity
  · intro i
    apply (mul_le_mul_iff_right₀ pt).mp
    have e := T.evens i i.isLt
    have o := T.odds i i.isLt
    have u := oddSteps_le t x
    have s : (T.E i:ℝ) + T.O i ≤ t := by exact_mod_cast (show T.E i+T.O i ≤ t by omega)
    linarith only [(f.even_bounds T i).1,(f.odd_bounds T i).1,s]
  · exact ⟨le_of_lt (pos_of_mul_pos_right ((h_nonneg x).trans_lt f.cost) pt.le),start_cap j⟩
  · change 0 ≤ 1-Mode.evenShare j ∧ 1-Mode.evenShare j ≤ 1
    have u : (j.val:ℝ)+1≤4096 := by exact_mod_cast (show j.val+1≤4096 from j.isLt)
    unfold Mode.evenShare
    constructor <;> linarith only [u,Nat.cast_nonneg (α:=ℝ) j.val]
  simp only [mesh,grid,startCost]
  linarith

end Fits

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
