import RemoteAxes
import RemoteFourLines

/-!
# Two pairs always miss a closed right-angle wedge
-/

namespace OrourkeSofa.Remote.TwoLines

open Set Matrix FiveLines
noncomputable section

variable {x y : P}

theorem positive (h : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (Fintype.sum_nonneg fun i => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

theorem projections (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ u, u ⬝ᵥ x ≠ 0 ∧ u ⬝ᵥ y ≠ 0 := by
  by_cases a : x ⬝ᵥ y = 0
  · refine ⟨x+y,?_,?_⟩
    · rw [add_dotProduct,dotProduct_comm y x,a,add_zero]
      exact (positive hx).ne'
    rw [add_dotProduct,a,zero_add]
    exact (positive hy).ne'
  exact ⟨x,(positive hx).ne',a⟩

theorem missed (hx : x ≠ 0) (hy : y ≠ 0) : ¬Views.weak (FiveLines.signed {x,y}) := by
  intro cover
  obtain ⟨u,a,b⟩ := projections hx hy
  obtain ⟨v,hv,i,j⟩ := FourLines.perpendicular x y
  have hu : u ≠ 0 := fun e => a (by simp [e])
  let t := Real.sqrt ((u ⬝ᵥ u)/(v ⬝ᵥ v))
  have z : t^2*(v ⬝ᵥ v) = u ⬝ᵥ u := by
    rw [Real.sq_sqrt (div_nonneg (positive hu).le (positive hv).le),
      div_mul_cancel₀ _ (positive hv).ne']
  let p := t • v + u
  let q := t • v - u
  have g : p ⬝ᵥ q = 0 := by
    simp only [p,q,add_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm u v]
    linarith
  have h (w : P) (h : v ⬝ᵥ w = 0) (k : u ⬝ᵥ w ≠ 0) : (p ⬝ᵥ w)*(q ⬝ᵥ w) < 0 := by
    simp only [p,q,add_dotProduct,sub_dotProduct,smul_dotProduct,h,smul_zero,zero_add,zero_sub]
    linarith [sq_pos_of_ne_zero k]
  have α := h x i a
  have β := h y j b
  have n : p ≠ 0 := by intro e; simp [e] at α
  have m : q ≠ 0 := by intro e; simp [e] at α
  obtain ⟨w,hw,r,s⟩ := cover p q n m g
  have d (w : P) (hw : w ∈ ({x,y} : Set P)) : (p ⬝ᵥ w)*(q ⬝ᵥ w) < 0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl
    · exact α
    exact β
  refine (mul_nonneg r s).not_gt ?_
  rcases hw with e|e
  · exact d w e
  simpa using d (-w) e

#print axioms positive
#print axioms projections
#print axioms missed

end
end OrourkeSofa.Remote.TwoLines
