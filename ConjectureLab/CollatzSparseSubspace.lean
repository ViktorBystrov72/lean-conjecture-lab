module

public import ConjectureLab.CollatzSparseProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pass from the integer subspace theorem to the sparse input

The external input here uses only the classical rational-coefficient
case of the subspace theorem. Sup norms, prime factors and the finite
union of rational hyperplanes are handled inside this library.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

/-- The integer subspace conclusion for our family of rational matrices. -/
def RationalCase : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (c : Fin k → ℚ) (ε : ℝ), 0 < ε →
    ∃ U : Finset (Submodule ℚ (Fin (k+1) → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ w : Fin (k+1) → ℤ, w ≠ 0 → product c w ≤ ‖w‖ ^ (-ε) →
        ∃ W ∈ U, (fun i => (w i : ℚ)) ∈ W

theorem hyperplane (W : Submodule ℚ (Fin d → ℚ)) (small : W ≠ ⊤) :
    ∃ a : Fin d → ℚ, a ≠ 0 ∧ ∀ v : Fin d → ℕ, (fun i => (v i : ℚ)) ∈ W → form a v = 0 := by
  obtain ⟨f,ne,le⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr small)
  let a := fun i => f (Pi.basisFun ℚ (Fin d) i)
  have e (w : Fin d → ℚ) : f w = ∑ i, a i * w i := by
    conv_lhs => rw [← (Pi.basisFun ℚ (Fin d)).sum_repr w]
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,a,mul_comm]
  refine ⟨a,?_,fun v hv => ?_⟩
  · intro zero
    apply ne
    ext w
    simp [e,zero]
  · exact (e _).symm.trans (LinearMap.mem_ker.mp (le hv))

theorem Saving.real_bound (e : Saving h x u t) (ph : 0 < h) :
    (x:ℝ) / 2^t ≤ ((3^u*x:ℕ):ℝ)^(-(h:ℝ)⁻¹) := by
  have px := e.pos
  have nz : (h:ℝ) ≠ 0 := by positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) ph.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity),neg_mul,inv_mul_cancel₀ nz,
    Real.rpow_neg_one,div_pow,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact_mod_cast e.bound

theorem RationalCase.input (s : RationalCase) : Input := by
  classical
  intro k pk c h ph
  obtain ⟨U,proper,cover⟩ := s k pk c (h:ℝ)⁻¹ (by positivity)
  have each (W : U) := hyperplane W.val (proper _ W.property)
  choose a nz vanish using each
  refine ⟨univ.image a,?_,?_⟩
  · intro b mb
    obtain ⟨W,_,rfl⟩ := mem_image.mp mb
    exact nz W
  · intro x u t e v hv div
    have px := e.pos
    have nonzero : integerPoint (3^u*x) v ≠ 0 := by
      intro z
      have j := congrFun z 0
      simp [integerPoint,px.ne'] at j
    have l := (product_le (fun i => (hv i).1) div).trans (e.real_bound ph)
    rw [← height_eq (fun i => (hv i).2)] at l
    obtain ⟨W,mw,mem⟩ := cover _ nonzero l
    let H : U := ⟨W,mw⟩
    exact ⟨a H,mem_image_of_mem _ (mem_univ H),vanish H _ (by
      simpa only [integerPoint,Int.cast_natCast] using mem)⟩

end
end Sparse
end ConjectureLab.Collatz
