import RemoteOctants

/-!
# The sharp margin for the twelve face diagonals

For any two orthogonal unit vectors a,b some signed face diagonal
has scalar product at least (sqrt 2 - 1)/2 with both vectors.
-/

namespace OrourkeSofa.Remote.FaceDiagonals

open Set Matrix Octants
noncomputable section

def margin := (Real.sqrt 2 - 1)/2

def faceStep (k : P) := direction k ∧ sqDist 0 k = 2

theorem fifth : 1/5 < margin := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold margin
  nlinarith [Real.sqrt_nonneg 2]

variable {x y z u v w : ℝ}

theorem large (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (p : y ≤ x) (q : z ≤ x)
    (h : x^2 + y^2 + z^2 = 2) : 2*Real.sqrt 2 ≤ 2*x+y+z := by
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [h,mul_nonneg hy (sub_nonneg.mpr p),mul_nonneg hz (sub_nonneg.mpr q),
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sq_nonneg (x-Real.sqrt 2)]

theorem small (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (p : y ≤ x) (q : z ≤ x)
    (h : u^2 + v^2 + w^2 = 2) (d : x*u+y*v+z*w = 0) :
    |u+v| + |u+w| ≤ 2 := by
  have a : |v|+|w| ≤ 2 := by
    nlinarith only [sq_nonneg (|v|-|w|),sq_nonneg (|v|+|w|-2),sq_abs v,sq_abs w,h,
      sq_nonneg u]
  have b : |2*u+v+w| ≤ 2 := by
    apply le_of_mul_le_mul_left _ hx
    calc
      _ = |(x-2*y)*v + (x-2*z)*w| := by
        rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx,
          show x*(2*u+v+w) = (x-2*y)*v+(x-2*z)*w by linarith]
      _ ≤ |(x-2*y)*v| + |(x-2*z)*w| := abs_add_le _ _
      _ ≤ x*|v|+x*|w| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩)
          (abs_nonneg _)) (mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _))
      _ ≤ x*2 := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left a hx.le
  have c : |v-w| ≤ 2 := (abs_sub _ _).trans a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  obtain ⟨c₁,c₂⟩ := abs_le.mp c
  rcases le_total 0 (u+v) with i|i <;> rcases le_total 0 (u+w) with j|j <;>
    simp only [abs_of_nonneg, abs_of_nonpos,i,j] <;> linarith

theorem pair (hy : 0 ≤ y) (hz : 0 ≤ z) (p : y ≤ x) (q : z ≤ x)
    (g : x^2 + y^2 + z^2 = 2) (h : u^2 + v^2 + w^2 = 2) (d : x*u+y*v+z*w = 0) :
    2*margin ≤ x+y-|u+v| ∨ 2*margin ≤ x+z-|u+w| := by
  have hx : 0 < x := by
    by_contra! m
    rw [show x = 0 by linarith,show y = 0 by linarith,show z = 0 by linarith] at g
    norm_num at g
  unfold margin
  by_contra! i
  linarith [large hx hy hz p q g,small hx hy hz p q h d]

def spike (i : Fin 3) (e : ℝ) : P := fun j => if i = j then e else 0

theorem dot (a : P) (i : Fin 3) (e : ℝ) : a ⬝ᵥ spike i e = a i * e := by
  simp [spike,dotProduct]

theorem step {i j : Fin 3} {s t : ℝ} (h : i ≠ j) (hs : |s| = 1) (ht : |t| = 1) :
    faceStep (spike i s + spike j t) := by
  let k := spike i s + spike j t
  have f : sqDist 0 k = 2 := by
    have g : sqDist 0 k = k ⬝ᵥ k := by simp [sqDist,dotProduct,Fin.sum_univ_three,sq]
    rw [g,show k = spike i s + spike j t from rfl,dotProduct_add,dot,dot]
    have a : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
    have b : t^2 = 1 := by rw [← sq_abs,ht,one_pow]
    simp [spike,h,Ne.symm h]
    linarith
  refine ⟨⟨fun e => ?_,fun l => ?_⟩,f⟩
  · change k = 0 at e
    norm_num [e,sqDist] at f
  · by_cases a : i = l
    · subst l
      simp [spike,Ne.symm h,hs]
    by_cases b : j = l <;> simp [spike,a,b,ht]

theorem reorder (i : Fin 3) : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧
    ∀ f : P, f 0+f 1+f 2 = f i+f j+f l := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide,fun _ => rfl⟩
  · exact ⟨0,2,by decide,by decide,fun _ => by simp; ring⟩
  · exact ⟨0,1,by decide,by decide,fun _ => by simp; ring⟩

theorem choose {a b : P} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    ∃ k, faceStep k ∧ margin ≤ a ⬝ᵥ k ∧ margin ≤ b ⬝ᵥ k := by
  let e := fun i => sgn (a i+b i)
  let s : P := fun i => e i*(a i+b i)
  let d : P := fun i => e i*(a i-b i)
  have es (i) : |e i| = 1 := (signs _).1
  have norm (i) : e i^2 = 1 := (signs _).2.2
  have pos (i) : 0 ≤ s i := by
    unfold s e
    rw [(signs _).2.1]
    exact abs_nonneg _
  obtain ⟨i,_,m⟩ := Set.exists_max_image univ s finite_univ univ_nonempty
  obtain ⟨j,l,hj,hl,r⟩ := reorder i
  simp only [dotProduct,Fin.sum_univ_three] at ha hb hab
  have g : s i^2 + s j^2 + s l^2 = 2 := by
    rw [← r (fun t => s t^2)]
    simp only [s,mul_pow,norm,one_mul]
    linarith
  have h : d i^2 + d j^2 + d l^2 = 2 := by
    rw [← r (fun t => d t^2)]
    simp only [d,mul_pow,norm,one_mul]
    linarith
  have w (t) : s t*d t = (a t+b t)*(a t-b t) := by
    unfold s d
    rw [mul_mul_mul_comm,← sq,norm,one_mul]
  have c : s i*d i+s j*d j+s l*d l = 0 := by
    rw [← r (fun t => s t*d t),w,w,w]
    linarith
  obtain ⟨n,z,v⟩ : ∃ n, i ≠ n ∧ 2*margin ≤ s i+s n-|d i+d n| := by
    rcases pair (pos j) (pos l) (m j (mem_univ _)) (m l (mem_univ _)) g h c with r|r
    · exact ⟨j,hj,r⟩
    · exact ⟨l,hl,r⟩
  refine ⟨_,step z (es i) (es n),?_⟩
  rw [dotProduct_add,dot,dot,dotProduct_add,dot,dot]
  have v₁ := le_abs_self (d i + d n)
  have v₂ := neg_le_abs (d i + d n)
  unfold s d at *
  constructor <;> linarith only [v,v₁,v₂]

def right : P := ![Real.sqrt 2 / 2,1/2,1/2]
def left : P := ![Real.sqrt 2 / 2,-1/2,-1/2]

theorem orthogonal : right ⬝ᵥ right = 1 ∧ left ⬝ᵥ left = 1 ∧ right ⬝ᵥ left = 0 := by
  simp [dotProduct,Fin.sum_univ_three,right,left]
  constructor <;> try constructor
  all_goals linarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem sharp {k : P} (h : faceStep k) : min (right ⬝ᵥ k) (left ⬝ᵥ k) ≤ margin := by
  have len := h.2
  simp [sqDist] at len
  have alt (i : Fin 3) : k i = 0 ∨ k i = 1 ∨ k i = -1 := by
    rcases h.1.2 i with r|r
    · exact Or.inl r
    exact Or.inr ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp r)
  have t := fifth
  have n := Real.sqrt_nonneg 2
  rw [min_le_iff]
  simp [dotProduct,Fin.sum_univ_three,right,left]
  unfold margin at *
  rcases alt 0 with a|a|a
  · simp only [a] at *
    by_contra! d
    linarith
  · rcases alt 1 with b|b|b <;> rcases alt 2 with c|c|c <;>
      norm_num [a,b,c] at len <;> simp only [a,b,c] <;> by_contra! d <;> linarith
  · simp only [a] at *
    by_contra! d
    linarith

#print axioms fifth
#print axioms large
#print axioms small
#print axioms pair
#print axioms dot
#print axioms step
#print axioms reorder
#print axioms choose
#print axioms orthogonal
#print axioms sharp

end
end OrourkeSofa.Remote.FaceDiagonals
