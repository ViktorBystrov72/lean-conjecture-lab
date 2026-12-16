import RemoteTimedPassage
import RemoteGapRefinement

/-!
# Refinement of the finite time tables

Keep the even samples, replace each rotation cell by its parent and
round the translation down. Simultaneously project the material cubes.
The extra displacement consumes exactly the spare half of the tolerances.
-/

namespace OrourkeSofa.Remote.TimedRefine

open Set Matrix Limit Schedule TimeMesh PoseSamples TimedCode Padded

variable {n R : ℕ} {D : ℕ → ℕ} {M : ℚ}

def twice (a : Tick n) : Tick (2*n) := ⟨2*a.val,by have := a.isLt; omega⟩

def half (b : Shift (2*n) R) : Shift n R :=
  fun i => ⟨(b i).val/2,by
    have h := (b i).isLt
    have e : 2*R*(2*n) = 2*(2*R*n) := by ring
    omega⟩

noncomputable section

def reduce (z : Code (2*n) R) : Code n R := (faceParent z.1,half z.2)
def project (A : Tick (2*n) → Code (2*n) R) (a : Tick n) := reduce (A (twice a))

theorem even_time (hn : 0 < n) (a : Tick n) :
    node (twice_pos hn) (twice a) = node hn a := by
  apply Subtype.ext
  simp only [node,twice,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem start_time (n : ℕ) : twice (0 : Tick n) = 0 := by apply Fin.ext; simp [twice]
theorem end_time (n : ℕ) : twice (Fin.last n) = Fin.last (2*n) := by apply Fin.ext; simp [twice]

theorem scale (n : ℕ) : step n = 2*step (2*n) := by
  unfold step
  push_cast
  ring

theorem shift (hn : 0 < n) (b : Shift (2*n) R) (i : Fin 3) :
    |(offset b i:ℝ)-offset (half b) i| ≤ step (2*n) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have a : 2*(((b i).val/2:ℕ):ℝ) ≤ (b i).val := by exact_mod_cast Nat.mul_div_le (b i).val 2
  have c : ((b i).val:ℝ) ≤ 2*(((b i).val/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show (b i).val ≤ 2*((b i).val/2)+1 by omega)
  unfold offset half step
  push_cast
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem spin (hn : 0 < n) (j : Facet (2*n)) (i k : Fin 3) :
    |matrixOf (facetCenter j) i k - matrixOf (facetCenter (faceParent j)) i k| ≤
      2*step (2*n) := by
  have a := facet_inside hn _ (facet_marked (faceParent j))
  have b := facet_inside (twice_pos hn) _ (facet_marked j)
  have d := step_nonneg (2*n)
  have z : (0:P) ∈ box := by simp [box]
  have ez : (Pi.single k (1:ℝ):P) ∈ box := by
    fin_cases k <;> norm_num [box,Pi.single_apply]
  have tr (p : P) : Near p p (step (2*n)/2) := fun i => by simp; positivity
  have hi := difference_error d a b (center_parent j) ez z (tr _) (tr _) i
  have lo := difference_error d a b (center_parent j) z ez (tr _) (tr _) i
  simp only [← matrix_action a,← matrix_action b,mulVec_zero,Pi.zero_apply,
    mulVec_single_one,col_apply] at hi lo
  rw [abs_le]
  constructor <;> linarith

theorem change (hn : 0 < n) (z : Code (2*n) R) (i : Axis) :
    |coord (position z) i-coord (position (reduce z)) i| ≤ 2*step (2*n) := by
  rcases i with ⟨i,_|k⟩
  · exact (shift hn z.2 i).trans (by linarith [step_nonneg (2*n)])
  · exact spin hn z.1 i k

theorem center (hn : 0 < n) (z : Code (2*n) R) (i : Index (2*n)) :
    Near (place (position z) i) (place (position (reduce z)) (parent i)) (5*step (2*n)) := by
  intro k
  have a := abs_le.mp (GapRefinement.close hn z.1 i (position z).2 k)
  have b := abs_le.mp (shift hn z.2 k)
  change -(Padded.error (2*n)) ≤ place (position z) i k-
    place ((position (reduce z)).1,(position z).2) (parent i) k ∧ _ at a
  rcases a with ⟨a,c⟩
  change place (position z) i k - place ((position (reduce z)).1,(position z).2)
    (parent i) k ≤ Padded.error (2*n) at c
  simp only [place,applyPose,position,reduce,Pi.add_apply,Padded.error] at a c ⊢
  rw [abs_le]
  constructor <;> linarith

variable {A : Tick (2*n) → Code (2*n) R} {S : Finset (Index (2*n))}

theorem pace_triangle {x y u v t d : ℝ}
    (a : |x-u| ≤ 2*d) (b : |y-v| ≤ 2*d) (c : |x-y| ≤ t+4*d) :
    |u-v| ≤ t+4*(2*d) := by
  rw [abs_le] at *
  constructor <;> linarith

theorem paced (hn : 0 < n) (h : pace (twice_pos hn) D (motion A)) :
    pace hn D (motion (project A)) := by
  intro j a b i
  have e : j.val < 2*n := by have := j.isLt; omega
  have u := h ⟨j.val,e⟩ (twice a) (twice b) i
  rw [even_time hn a,even_time hn b] at u
  rw [scale n]
  exact pace_triangle (change hn (A (twice a)) i) (change hn (A (twice b)) i) u

theorem kept (hn : 0 < n) {m : ℝ} (h : sites m (5*step (2*n)) S (motion A)) :
    sites m (5*step n) (S.image (parent (n:=n))) (motion (project A)) := by
  have e : 5*step n = 5*step (2*n)+5*step (2*n) := by rw [scale n]; ring
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,hp⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    simp only [motion,project,start_time]
    exact start_near (center hn (A 0) i) (h.1 ⟨i,hi⟩)
  · rintro ⟨_,hp⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    simp only [motion,project,end_time]
    exact (perturb (center hn (A (Fin.last (2*n))) i) m _).2.2 (h.2.1 ⟨i,hi⟩)
  · rintro a ⟨_,hp⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (perturb (center hn (A (twice a)) i) m _).1 (h.2.2 (twice a) ⟨i,hi⟩)

theorem parent_row (hn : 0 < n) (h : S ∈ rows M R D (2*n)) :
    S.image (parent (n:=n)) ∈ rows M R D n := by
  obtain ⟨A,k,p,w⟩ := (rows_iff M D S (twice_pos hn)).mp h
  refine (rows_iff M D _ hn).mpr ⟨project A,?_,paced hn p,kept hn w⟩
  rw [Discrete.linked_iff hn,Finset.coe_image]
  exact linked_parent hn ((Discrete.linked_iff (twice_pos hn) S).mp k)

theorem score (S : Finset (Index (2*n))) : size S ≤ size (S.image (parent (n:=n))) := by
  have c := parent_count (S:Set (Index (2*n)))
  rw [← Finset.coe_image,ncard_coe_finset,ncard_coe_finset] at c
  unfold size
  push_cast
  have b : (S.card:ℚ) ≤ 8*(S.image (parent (n:=n))).card := by exact_mod_cast c
  calc
    _ ≤ 8*((8*((S.image (parent (n:=n))).card:ℚ))/(2*(n:ℚ))^3) := by gcongr
    _ = _ := by ring

theorem coarse (hn : 0 < n) {v : ℚ} (h : passes M v R D (2*n)) : passes M v R D n := by
  obtain ⟨S,h,b⟩ := h
  exact ⟨_,parent_row hn h,b.trans (score S)⟩

#print axioms even_time
#print axioms start_time
#print axioms end_time
#print axioms scale
#print axioms shift
#print axioms spin
#print axioms change
#print axioms center
#print axioms pace_triangle
#print axioms paced
#print axioms kept
#print axioms parent_row
#print axioms score
#print axioms coarse

end
end OrourkeSofa.Remote.TimedRefine
