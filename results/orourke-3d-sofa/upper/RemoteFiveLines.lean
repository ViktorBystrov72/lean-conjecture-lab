import RemoteWedges

/-!
# Five pairs of directions meeting every open right-angle wedge

The five unsigned integer vectors form a weighted tight frame.
Any three span the space. Thus for nonzero orthogonal a,b some
direction has scalar products with a,b of the same strict sign.
-/

namespace OrourkeSofa.Remote.FiveLines

open Set Matrix
noncomputable section

def covers (D : Set P) :=
  ∀ a b : P, a ≠ 0 → b ≠ 0 → a ⬝ᵥ b = 0 → ∃ k ∈ D, 0 < a ⬝ᵥ k ∧ 0 < b ⬝ᵥ k

def u : P := ![0,1,-1]
def v : P := ![1,-1,0]
def w : P := ![1,-1,-1]
def r : P := ![2,1,0]
def s : P := ![1,1,2]

def frame : Set P := {u,v,w,r,s}
def signed (F : Set P) : Set P := {k | k ∈ F ∨ -k ∈ F}

def three (a b c d e : Prop) :=
  (a ∧ b ∧ c) ∨ (a ∧ b ∧ d) ∨ (a ∧ b ∧ e) ∨
  (a ∧ c ∧ d) ∨ (a ∧ c ∧ e) ∨ (a ∧ d ∧ e) ∨
  (b ∧ c ∧ d) ∨ (b ∧ c ∧ e) ∨ (b ∧ d ∧ e) ∨ (c ∧ d ∧ e)

theorem pigeonhole {a b c d e f g h i j : Prop}
    (h1 : a ∨ f) (h2 : b ∨ g) (h3 : c ∨ h) (h4 : d ∨ i) (h5 : e ∨ j) :
    three a b c d e ∨ three f g h i j := by
  unfold three
  grind

theorem independent {a : P} (h : three (a ⬝ᵥ u = 0) (a ⬝ᵥ v = 0) (a ⬝ᵥ w = 0)
    (a ⬝ᵥ r = 0) (a ⬝ᵥ s = 0)) : a = 0 := by
  simp [u,v,w,r,s,dotProduct,Fin.sum_univ_three,three] at h
  rcases h with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|
    ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩ <;>
    ext l <;> fin_cases l <;> simp <;> linarith

def pair (a b k : P) : ℝ := (a ⬝ᵥ k)*(b ⬝ᵥ k)

theorem tight (a b : P) :
    12*pair a b u + 5*pair a b v + 6*pair a b w + 4*pair a b r + 3*pair a b s =
      30*(a ⬝ᵥ b) := by
  simp [pair,u,v,w,r,s,dotProduct,Fin.sum_univ_three]
  ring

theorem positive {a b : P} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ⬝ᵥ b = 0) :
    ∃ k ∈ frame, 0 < pair a b k := by
  by_contra! bad
  have i := bad u (by simp [frame])
  have j := bad v (by simp [frame])
  have l := bad w (by simp [frame])
  have m := bad r (by simp [frame])
  have n := bad s (by simp [frame])
  have t := tight a b
  rw [h] at t
  have z (k : P) (e : pair a b k = 0) := mul_eq_zero.mp e
  rcases pigeonhole (z u (by linarith)) (z v (by linarith)) (z w (by linarith))
    (z r (by linarith)) (z s (by linarith)) with g|g
  · exact ha (independent g)
  exact hb (independent g)

theorem cover : covers (signed frame) := by
  intro a b ha hb h
  obtain ⟨k,e,m⟩ := positive ha hb h
  rcases mul_pos_iff.mp m with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨k,Or.inl e,i,j⟩
  exact ⟨-k,Or.inr (by simpa),by simpa using i,by simpa using j⟩

theorem nonzero : (0 : P) ∉ signed frame := by
  have h : (0 : P) ∉ frame := by
    simp [frame,u,v,w,r,s,funext_iff]
    exact ⟨⟨1,by norm_num⟩,⟨0,by norm_num⟩,⟨0,by norm_num⟩,⟨0,by norm_num⟩,⟨0,by norm_num⟩⟩
  simpa [signed] using h

#print axioms pigeonhole
#print axioms independent
#print axioms tight
#print axioms positive
#print axioms cover
#print axioms nonzero

end
end OrourkeSofa.Remote.FiveLines
