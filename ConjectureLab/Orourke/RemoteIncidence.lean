module

public import ConjectureLab.Orourke.RemoteIntegers

/-!
# Closed incidence in integer coordinates

These equivalences keep all boundary contacts, including coincidences
of zero width in one or more coordinates.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Discrete

open Set RemoteGraph

noncomputable section

variable {n : ℕ} (hn : 0 < n)
include hn

lemma cross_cube (i j : Index n) (k : Fin 3) :
    bottom n i k ≤ topEnd n j k ↔ (i k).val ≤ (j k).val+1 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [bottom,topEnd,leftEnd,rightEnd,div_le_div_iff_of_pos_right h]
  norm_cast

theorem neighbors_iff (i j : Index n) :
    neighbors i j ↔ (cubeAt n i ∩ cubeAt n j).Nonempty := by
  have hi : bottom n i ≤ topEnd n i := (cube_marked i).1.trans (cube_marked i).2
  have hj : bottom n j ≤ topEnd n j := (cube_marked j).1.trans (cube_marked j).2
  rw [cubeAt,cubeAt,Icc_inter_Icc,nonempty_Icc,sup_le_iff,le_inf_iff,le_inf_iff]
  simp only [hi,hj,true_and,and_true,neighbors,Pi.le_def,← forall_and,cross_cube hn]

lemma m_pos : 0 < (m n : ℝ) := by simp [m,hn]

lemma face_endpoints (j : Facet n) (k : Fin 4) :
    (m n : ℝ) * faceVec leftEnd j k = (lo j k : ℝ) ∧
    (m n : ℝ) * faceVec rightEnd j k = (hi j k : ℝ) ∧
    (m n : ℝ) * facetCenter j k = (center j k : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hk : k = j.1
  · cases h : j.2.1 <;> simp [lo,hi,center,radius,facetCenter,faceVec,signCoord,hk,h]
  · simp [lo,hi,center,radius,facetCenter,faceVec,hk,m,leftEnd,rightEnd,middle]
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

lemma cross_face (j l : Facet n) (k : Fin 4) :
    faceVec leftEnd j k ≤ faceVec rightEnd l k ↔ lo j k ≤ hi l k := by
  rw [← mul_le_mul_iff_right₀ (m_pos hn),(face_endpoints hn j k).1,
    (face_endpoints hn l k).2.1,Int.cast_le]

theorem touches_iff (j l : Facet n) :
    touches j l ↔ (facetCell j ∩ facetCell l).Nonempty := by
  have hj : faceVec leftEnd j ≤ faceVec rightEnd j :=
    (facet_marked j).1.trans (facet_marked j).2
  have hl : faceVec leftEnd l ≤ faceVec rightEnd l :=
    (facet_marked l).1.trans (facet_marked l).2
  rw [facetCell,facetCell,Icc_inter_Icc,nonempty_Icc,sup_le_iff,le_inf_iff,le_inf_iff]
  simp only [hj,hl,true_and,and_true,touches,Pi.le_def,← forall_and,cross_face hn]

theorem starts_iff (j : Facet n) : starts j ↔ north ∈ facetCell j := by
  have hp (k : Fin 4) : (m n : ℝ) * north k = pole n k := by
    fin_cases k <;> simp [north,pole]
  rw [facetCell,mem_Icc,Pi.le_def,Pi.le_def,← forall_and]
  apply forall_congr'
  intro k
  apply and_congr
  · rw [← mul_le_mul_iff_right₀ (m_pos hn),(face_endpoints hn j k).1,hp,Int.cast_le]
  · rw [← mul_le_mul_iff_right₀ (m_pos hn),(face_endpoints hn j k).2.1,hp,Int.cast_le]

end
end OrourkeSofa.Remote.Discrete
