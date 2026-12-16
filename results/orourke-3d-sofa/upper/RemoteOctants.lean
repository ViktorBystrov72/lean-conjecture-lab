import RemoteReconstruct

/-!
# Twenty-six material directions meet every rotated open octant

Use signed coordinate prefixes of the rotated diagonal. A positive
margin of one sixth will also give cones missing the entire body.
-/

namespace OrourkeSofa.Remote.Octants

open Set Matrix SafeCore
noncomputable section

def direction (k : P) := k ≠ 0 ∧ ∀ i, k i = 0 ∨ |k i| = 1

def large (r u : ℝ) :=
  (r = 1 ∧ 781/500 < u) ∨ (r = 2 ∧ 1077/500 < u) ∨ (r = 3 ∧ 1303/500 < u)

theorem sorted {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (h1 : x ≤ 781/500) (h2 : x+y ≤ 1077/500) (h3 : x+y+z ≤ 1303/500) :
    x^2 + y^2 + z^2 < 3 := by
  have h : x^2 + y^2 + z^2 ≤ 781/500*x + 296/500*y + 226/500*z := by
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h3 hz]
  linarith

theorem large_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : x^2 + y^2 + z^2 = 3) :
    781/500 < x ∨ 781/500 < y ∨ 781/500 < z ∨ 1077/500 < x+y ∨ 1077/500 < x+z ∨
      1077/500 < y+z ∨ 1303/500 < x+y+z := by
  by_contra! h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  rcases le_total y x with hyx | hxy
  · rcases le_total z y with hzy | hyz
    · linarith [sorted hz hzy hyx h1 h4 h7]
    · rcases le_total z x with hzx | hxz
      · linarith [sorted hy hyz hzx h1 h5 (by linarith)]
      · linarith [sorted hy hyx hxz h3 (by linarith) (by linarith)]
  · rcases le_total z x with hzx | hxz
    · linarith [sorted hz hzx hxy h2 (by linarith) (by linarith)]
    · rcases le_total z y with hzy | hyz
      · linarith [sorted hx hxz hzy h2 h6 (by linarith)]
      · linarith [sorted hx hxy hyz h3 (by linarith) (by linarith)]

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem signs (x : ℝ) : |sgn x| = 1 ∧ sgn x*x = |x| ∧ sgn x ^ 2 = 1 := by
  unfold sgn
  split
  · next h => norm_num [abs_of_neg h]
  · next h => norm_num [abs_of_nonneg (not_lt.mp h)]

theorem select (s : P) (hs : sqDist 0 s = 3) :
    ∃ k : P, direction k ∧ large (sqDist 0 k) (k ⬝ᵥ s) := by
  have h : |s 0|^2 + |s 1|^2 + |s 2|^2 = 3 := by simpa [sqDist] using hs
  have a (x : ℝ) := (signs x).1
  have b (x : ℝ) := (signs x).2.1
  have c (x : ℝ) := (signs x).2.2
  suffices h' : ∃ k : P, (∀ i, k i = 0 ∨ |k i| = 1) ∧ large (sqDist 0 k) (k ⬝ᵥ s) by
    obtain ⟨k, hk, hl⟩ := h'
    refine ⟨k, ⟨?_, hk⟩, hl⟩
    intro h0
    rw [h0] at hl
    norm_num [large,sqDist] at hl
  rcases large_sum (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) h with
    h0 | h1 | h2 | h01 | h02 | h12 | h012
  · refine ⟨![sgn (s 0),0,0], ?_, Or.inl ?_⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h0
  · refine ⟨![0,sgn (s 1),0], ?_, Or.inl ?_⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h1
  · refine ⟨![0,0,sgn (s 2)], ?_, Or.inl ?_⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h2
  · refine ⟨![sgn (s 0),sgn (s 1),0], ?_, Or.inr (Or.inl ?_)⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h01
  · refine ⟨![sgn (s 0),0,sgn (s 2)], ?_, Or.inr (Or.inl ?_)⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h02
  · refine ⟨![0,sgn (s 1),sgn (s 2)], ?_, Or.inr (Or.inl ?_)⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h12
  · refine ⟨![sgn (s 0),sgn (s 1),sgn (s 2)], ?_, Or.inr (Or.inr ?_)⟩
    · intro i; fin_cases i <;> simp [a]
    · norm_num [sqDist,dotProduct,Fin.sum_univ_three,b,c]; exact h012

theorem coordinate {x y z : ℝ} (h : large (x^2+y^2+z^2) (x+y+z)) : 1/6 < x := by
  by_contra! a
  have bound (c : ℝ) (p : 1 < c) (q : c < x+y+z) :
      3*(1/6)^2-2*c*(1/6)+c^2 < 2*(x^2+y^2+z^2) := by
    have k := mul_pos (show 0 < x+y+z-c by linarith) (show 0 < y+z+c-x by linarith)
    linarith only [k,sq_nonneg (y-z),sq_nonneg (x-1/6),
      mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 2*c-1 by linarith)]
  rcases h with ⟨e,b⟩|⟨e,b⟩|⟨e,b⟩ <;> linarith [bound _ (by norm_num) b]

theorem choose {R : Mat} (h : R ∈ SO) :
    ∃ k : P, direction k ∧ 1/6 < (R *ᵥ k) 0 ∧ 1/6 < -(R *ᵥ k) 1 ∧ 1/6 < (R *ᵥ k) 2 := by
  let v : P := ![1,-1,1]
  have n : sqDist 0 (Rᵀ *ᵥ v) = 3 := by
    have z := rotation_rigid (transpose_mem h) 0 v
    rw [mulVec_zero] at z
    exact z.trans (by norm_num [sqDist,v])
  obtain ⟨k,i,l⟩ := select _ n
  have a := rotation_rigid h 0 k
  rw [mulVec_zero] at a
  have e : k ⬝ᵥ (Rᵀ *ᵥ v) = (R *ᵥ k) 0 + (-(R *ᵥ k) 1) + (R *ᵥ k) 2 := by
    simp [v,dotProduct,mulVec,Fin.sum_univ_three]
    ring
  rw [← a,e] at l
  let x := (R *ᵥ k) 0
  let y := -(R *ᵥ k) 1
  let z := (R *ᵥ k) 2
  have f : large (x^2+y^2+z^2) (x+y+z) := by simpa [sqDist,x,y,z] using l
  refine ⟨k,i,coordinate f,coordinate (y:=x) (z:=z) ?_,coordinate (y:=x) (z:=y) ?_⟩
  · rwa [add_comm (y^2) (x^2),add_comm y x]
  · rw [show z^2+x^2+y^2 = x^2+y^2+z^2 by ring,show z+x+y = x+y+z by ring]
    exact f


variable {B : Set P} {p q k : P} {R : Mat}

def cone (k p q : P) :=
  ∃ t : ℝ, 0 < t ∧ sqDist (p+t • k) q ≤ (t/6)^2

def allCones (B : Set P) := {p | ∀ k, direction k → ∃ q ∈ B, cone k p q}
def allRays (B : Set P) := {p | ∀ k, direction k → ∃ t : ℝ, 0 < t ∧ p+t • k ∈ B}

theorem negate (i : direction k) : direction (-k) := by
  exact ⟨neg_ne_zero.mpr i.1,fun j => by simpa using i.2 j⟩

theorem wider (B : Set P) : allRays B ⊆ allCones B := by
  intro p h k i
  obtain ⟨t,a,b⟩ := h k i
  exact ⟨_,b,t,a,by simp [sqDist]; positivity⟩

theorem error (h : R ∈ SO) (t : ℝ) (ht : 0 < t) (b : sqDist (p+t • k) q ≤ (t/6)^2)
    (i : Fin 3) : |(R *ᵥ q) i - ((R *ᵥ p) i + t*(R *ᵥ k) i)| ≤ t/6 := by
  have e : sqDist 0 (q-(p+t • k)) ≤ (t/6)^2 := by
    simpa only [sqDist,Pi.zero_apply,Pi.sub_apply,sub_zero] using b
  have a := Clamp.rotated_bound (g:=(R,0)) (by positivity) e h i
  simpa [mulVec_sub,mulVec_add,mulVec_smul] using a

theorem up (h : R ∈ SO) (x : 1/6 < (R *ᵥ k) 0) (y : 1/6 < -(R *ᵥ k) 1)
    (z : 1/6 < (R *ᵥ k) 2) (i : cone k p q) : SafeCore.below (R *ᵥ p) (R *ᵥ q) := by
  obtain ⟨t,a,b⟩ := i
  exact ⟨by linarith [(abs_le.mp (error h t a b 0)).1,mul_lt_mul_of_pos_left x a],
    by linarith [(abs_le.mp (error h t a b 1)).2,mul_lt_mul_of_pos_left y a],
    by linarith [(abs_le.mp (error h t a b 2)).1,mul_lt_mul_of_pos_left z a]⟩

theorem down (h : R ∈ SO) (x : 1/6 < (R *ᵥ k) 0) (y : 1/6 < -(R *ᵥ k) 1)
    (z : 1/6 < (R *ᵥ k) 2) (i : cone (-k) p q) : SafeCore.below (R *ᵥ q) (R *ᵥ p) := by
  obtain ⟨t,a,b⟩ := i
  have e (j) := abs_le.mp (error h t a b j)
  simp only [mulVec_neg,Pi.neg_apply] at e
  exact ⟨by linarith [(e 0).2,mul_lt_mul_of_pos_left x a],
    by linarith [(e 1).1,mul_lt_mul_of_pos_left y a],
    by linarith [(e 2).2,mul_lt_mul_of_pos_left z a]⟩

theorem sufficient (B : Set P) : allCones B ⊆ core B := by
  intro p hp A h
  obtain ⟨k,i,x,y,z⟩ := choose h
  obtain ⟨a,u,g⟩ := hp (-k) (negate i)
  obtain ⟨b,v,f⟩ := hp k i
  exact ⟨a,u,b,v,down h x y z g,up h x y z f⟩

theorem inside (c : IsCompact B) : interior B ⊆ allRays (frontier B) :=
  fun _ hx _ i => PoseClass.ray_hit c hx i.1

theorem missing (s : Saturation.saturated B) (c : IsCompact B) (b : IsConnected B)
    (hp : p ∈ frontier B) : ∃ k, direction k ∧ ∀ q ∈ B, ¬cone k p q := by
  by_contra! e
  have j : p ∈ B := c.isClosed.closure_eq ▸ hp.1
  exact hp.2 (Saturation.filled s c b j (sufficient B (show p ∈ allCones B from e)))

#print axioms sorted
#print axioms large_sum
#print axioms signs
#print axioms select
#print axioms coordinate
#print axioms choose
#print axioms negate
#print axioms wider
#print axioms error
#print axioms up
#print axioms down
#print axioms sufficient
#print axioms inside
#print axioms missing

end
end OrourkeSofa.Remote.Octants
