module

public import ConjectureLab.Orourke.RemoteIncidence
public import ConjectureLab.Orourke.RemoteSO3

/-!
# Exact reduction of all site tests to integer comparisons
-/

@[expose] public section

namespace OrourkeSofa.Remote.Discrete

open Set Matrix RemoteGrid

noncomputable section

variable {n : ℕ}

def realPoint (x : Z3) : P := fun i => (x i : ℝ)
def realQuat (x : Z4) : Q := fun i => (x i : ℝ)

lemma cast_norm (q : Z4) : (normSq q : ℝ) = weight (realQuat q) := by
  simp [weight,normSq,realQuat]

lemma cast_action (q : Z4) (p : Z3) :
    realPoint (action q p) = numerator (realQuat q) *ᵥ realPoint p := by
  rw [numerator_action]
  funext i
  fin_cases i <;> simp [realPoint,realQuat,action,matrixAction]

variable (hn : 0 < n)
include hn

lemma center_cast (j : Facet n) : realQuat (center j) = (m n : ℝ) • facetCenter j := by
  funext k
  exact (face_endpoints hn j k).2.2.symm

lemma norm_positive (j : Facet n) : 0 < (normSq (center j) : ℝ) := by
  rw [cast_norm,center_cast hn,weight_scale]
  exact mul_pos (pow_pos (m_pos hn) _) (weight_pos (facet_inside hn _ (facet_marked j)))

lemma index_delta (a b : Index n) :
    realPoint (point a) - realPoint (point b) = (n : ℝ) • (siteAt a - siteAt b) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  funext i
  simp [realPoint,point,siteAt,middle]
  field_simp
  ring

lemma rotation_delta (j : Facet n) (a b : Index n) :
    realPoint (valueAt j a) - realPoint (valueAt j b) =
      ((n : ℝ) * (normSq (center j) : ℝ)) •
        (rot (facetCenter j) (siteAt a) - rot (facetCenter j) (siteAt b)) := by
  have hq := facet_inside hn _ (facet_marked j)
  have hR : matrixOf (realQuat (center j)) = matrixOf (facetCenter j) := by
    rw [center_cast hn,matrix_scale (m_pos hn).ne']
  have hw := (norm_positive hn j).ne'
  rw [cast_norm] at hw
  rw [valueAt,valueAt,cast_action,cast_action,← mulVec_sub,index_delta hn,mulVec_smul,
    ← matrix_action hq,← matrix_action hq,← hR,← mulVec_sub,matrixOf,smul_mulVec,
    cast_norm,smul_smul,mul_assoc,mul_inv_cancel₀ hw,mul_one]

theorem gate_iff (j : Facet n) (k : Fin 3) (a b : Index n) :
    gate j k a b ↔ rot (facetCenter j) (siteAt a) k -
      rot (facetCenter j) (siteAt b) k ≤ tol n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have d := congr_fun (rotation_delta hn j a b) k
  simp only [Pi.sub_apply,realPoint,Pi.smul_apply,smul_eq_mul] at d
  have t : (threshold j : ℝ) = ((n : ℝ) * (normSq (center j) : ℝ)) * tol n := by
    simp only [threshold,tol,step,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    field_simp
  rw [gate,← Int.cast_le (R:=ℝ),Int.cast_sub,d,t,
    mul_le_mul_iff_right₀ (mul_pos hp (norm_positive hn _))]

lemma slab_iff (S : Finset (Index n)) (j : Facet n) (k : Fin 3) :
    slab S j k ↔ Slab (tol n) (fun i : (S : Set (Index n)) =>
       rot (facetCenter j) (siteAt i.val) k) := by
  unfold slab Slab
  simp only [gate_iff hn]
  rfl

theorem retained_iff (S : Finset (Index n)) (v : Bool × Facet n) :
    retained S v ↔ accepts v.1 (tol n) (facetCenter v.2) ((material hn).sites (S : Set _)) := by
  rcases v with ⟨(_|_),j⟩
  · change lower S j ↔ Lower _ _ _ _
    simp only [lower,Lower,slab_iff hn,gate_iff hn]
    rfl
  · change upper S j ↔ Upper _ _ _ _
    simp only [upper,Upper,slab_iff hn,gate_iff hn]
    rfl

end
end OrourkeSofa.Remote.Discrete
