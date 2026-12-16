import RemoteFiveLines
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Four unoriented lines always miss an open right-angle wedge
-/

namespace OrourkeSofa.Remote.FourLines

open Matrix FiveLines
noncomputable section

theorem perpendicular (a b : P) :
    ∃ c : P, c ≠ 0 ∧ c ⬝ᵥ a = 0 ∧ c ⬝ᵥ b = 0 := by
  by_contra bad
  have zero (c : P) (g : a ⬝ᵥ c = 0) (h : b ⬝ᵥ c = 0) : c = 0 :=
    Classical.byContradiction fun e => bad ⟨c,e,(dotProduct_comm _ _).trans g,(dotProduct_comm _ _).trans h⟩
  have z := zero (a ⨯₃ b) (dot_self_cross a b) (dot_cross_self a b)
  have j := congrFun z 2
  simp [cross_apply] at j
  have g := zero ![-a 1,a 0,0] (by simp [dotProduct,Fin.sum_univ_three]; ring)
    (by simp [dotProduct,Fin.sum_univ_three]; linarith)
  have h := zero ![-b 1,b 0,0] (by simp [dotProduct,Fin.sum_univ_three]; linarith)
    (by simp [dotProduct,Fin.sum_univ_three]; ring)
  have d := congrFun g 1
  have e := congrFun h 1
  simp at d e
  have f := zero ![1,0,0] (by simp [dotProduct,Fin.sum_univ_three,d])
    (by simp [dotProduct,Fin.sum_univ_three,e])
  have u := congrFun f 0
  simp at u

theorem missed (x y z t : P) : ¬covers (FiveLines.signed {x,y,z,t}) := by
  intro hcovers
  obtain ⟨a,ha,i,j⟩ := perpendicular x y
  obtain ⟨c,hc,l,k⟩ := perpendicular z a
  obtain ⟨b,hb,q,w,h⟩ :
      ∃ b : P, b ≠ 0 ∧ a ⬝ᵥ b = 0 ∧ b ⬝ᵥ z = 0 ∧ (a ⬝ᵥ t)*(b ⬝ᵥ t) ≤ 0 := by
    rw [dotProduct_comm] at k
    rcases le_total ((a ⬝ᵥ t)*(c ⬝ᵥ t)) 0 with e|e
    · exact ⟨c,hc,k,l,e⟩
    exact ⟨-c,neg_ne_zero.mpr hc,by simp [k],by simp [l],by simpa using e⟩
  have f (u : P) (hu : u ∈ ({x,y,z,t} : Set P)) : (a ⬝ᵥ u)*(b ⬝ᵥ u) ≤ 0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> simp [i,j,w,h]
  obtain ⟨u,m,p,r⟩ := hcovers a b ha hb q
  refine (mul_pos p r).not_ge ?_
  rcases m with s|s
  · exact f u s
  simpa using f (-u) s

#print axioms perpendicular
#print axioms missed

end
end OrourkeSofa.Remote.FourLines
