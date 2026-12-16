import RemotePadded

/-!
# Integer incidence of rotation cells in the matrix group

To test each intersection use one common sign for all four coordinates.
The center test for the initial rotation also allows either sign.
-/

namespace OrourkeSofa.Remote.SignedCells

open Set Discrete Limit RemoteGraph
variable {n : ℕ}

def opposite (j l : Facet n) := ∀ k, lo j k ≤ -lo l k ∧ -hi l k ≤ hi j k
def meet (j l : Facet n) := touches j l ∨ opposite j l
def south (j : Facet n) := ∀ k, lo j k ≤ -pole n k ∧ -pole n k ≤ hi j k
def initial (j : Facet n) := starts j ∨ south j

instance (j l : Facet n) : Decidable (opposite j l) := by unfold opposite; infer_instance
instance (j l : Facet n) : Decidable (meet j l) := by unfold meet; infer_instance
instance (j : Facet n) : Decidable (south j) := by unfold south; infer_instance
instance (j : Facet n) : Decidable (initial j) := by unfold initial; infer_instance

noncomputable section

theorem same {q r : Q} (hq : q ∈ face) (hr : r ∈ face) (e : matrixOf q = matrixOf r) :
    q = r ∨ q = -r := by
  have t : project (q,0) = project (r,0) := Prod.ext e rfl
  rcases same_pose hq hr t with a|a
  · exact Or.inl (congrArg Prod.fst a)
  · exact Or.inr (congrArg Prod.fst a)

variable (hn : 0 < n)
include hn

theorem opposite_iff (j l : Facet n) :
    opposite j l ↔ ∃ q ∈ facetCell j, -q ∈ facetCell l := by
  have cross (k : Fin 4) :
      (lo j k ≤ -lo l k ∧ -hi l k ≤ hi j k) ↔
      (faceVec leftEnd j k ≤ -faceVec leftEnd l k ∧
        -faceVec rightEnd l k ≤ faceVec rightEnd j k) := by
    apply and_congr
    · rw [← mul_le_mul_iff_right₀ (m_pos hn),mul_neg,(face_endpoints hn j k).1,
        (face_endpoints hn l k).1]
      norm_cast
    · rw [← mul_le_mul_iff_right₀ (m_pos hn),mul_neg,(face_endpoints hn l k).2.1,
        (face_endpoints hn j k).2.1]
      norm_cast
  constructor
  · intro h
    have a := fun k => (cross k).mp (h k)
    have b := (facet_marked j).1.trans (facet_marked j).2
    have c := (facet_marked l).1.trans (facet_marked l).2
    let q : Q := fun k => max (faceVec leftEnd j k) (-faceVec rightEnd l k)
    refine ⟨q,⟨fun _ => le_max_left _ _,fun k => max_le (b k) (a k).2⟩,?_,?_⟩
    · intro k
      exact le_neg.mpr (max_le (a k).1 (neg_le_neg (c k)))
    · intro k
      exact neg_le.mpr (le_max_right _ _)
  · rintro ⟨q,hq,hr⟩ k
    exact (cross k).mpr ⟨(hq.1 k).trans (le_neg.mp (hr.1 k)),
      (neg_le.mp (hr.2 k)).trans (hq.2 k)⟩

theorem meet_iff (j l : Facet n) :
    meet j l ↔ Meets (Padded.cell (orientations hn)) j l := by
  rw [meet,touches_iff hn,opposite_iff hn]
  constructor
  · rintro (⟨q,hq,hr⟩|⟨q,hq,hr⟩)
    · exact ⟨_,⟨q,hq,rfl⟩,q,hr,rfl⟩
    · exact ⟨_,⟨q,hq,rfl⟩,-q,hr,matrix_neg q⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,r,hr,e⟩
    rcases same (facet_inside hn l hr) (facet_inside hn j hq) e with rfl|rfl
    · exact Or.inl ⟨_,hq,hr⟩
    · exact Or.inr ⟨_,hq,hr⟩

theorem south_iff (j : Facet n) : south j ↔ -north ∈ facetCell j := by
  have hp (k : Fin 4) : (m n : ℝ) * (-north) k = (-pole n k : ℤ) := by
    fin_cases k <;> simp [north,pole]
  rw [facetCell,mem_Icc,Pi.le_def,Pi.le_def,← forall_and]
  apply forall_congr'
  intro k
  apply and_congr
  · rw [← mul_le_mul_iff_right₀ (m_pos hn),(face_endpoints hn j k).1,hp,Int.cast_le]
  · rw [← mul_le_mul_iff_right₀ (m_pos hn),(face_endpoints hn j k).2.1,hp,Int.cast_le]

theorem initial_iff (j : Facet n) : initial j ↔ (1:Mat) ∈ Padded.cell (orientations hn) j := by
  rw [initial,starts_iff hn,south_iff hn]
  constructor
  · rintro (h|h)
    · exact ⟨north,h,matrix_north⟩
    · exact ⟨-north,h,(matrix_neg _).trans matrix_north⟩
  · rintro ⟨q,hq,e⟩
    rcases same (facet_inside hn _ hq) north_face (e.trans matrix_north.symm) with rfl|rfl
    · exact Or.inl hq
    · exact Or.inr hq

#print axioms same
#print axioms opposite_iff
#print axioms meet_iff
#print axioms south_iff
#print axioms initial_iff

end
end OrourkeSofa.Remote.SignedCells
