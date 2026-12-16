import RemoteRail

/-!
# Wall bounds along the three segments

The first two variables are the horizontal distance to the right
wall and the height over the floor, both multiplied by the yaw
denominator s. The z coordinate needs no rescaling.
-/

namespace OrourkeSofa.Remote.RailWalls

open Set Rail Wing
noncomputable section

def X (t L u d a h : ℝ) := (1-a)*L-h*(u+d*t)
def Y (t L u d a h : ℝ) := floorGap t (left L u) d+(a*L+h*u)*t-h*d
def Z (p q a h : ℝ) := (1-a)*p+h*q

def fits (s X Y Z e : ℝ) : Prop :=
  e*s ≤ X ∧ X ≤ (8-e)*s ∧ e*s ≤ Y ∧ Y ≤ (8-e)*s ∧
  e ≤ Z ∧ Z ≤ 1-e ∧ (X ≤ (1-e)*s ∨ Y ≤ (1-e)*s)

def bar (a h : ℝ) : Prop :=
  h ∈ Icc (0:ℝ) 1 ∧ 5/16*h ≤ a ∧ a ≤ 1-5/16*h ∧
    (a = 5/16*h ∨ h = 1 ∨ a = 1-5/16*h)

variable {t p q L u d s a h : ℝ}

theorem along (g : Data t p q L u d s) :
    0 < right L u-d*t ∧ left L u*t-d ≤ 1 ∧ s ≤ 142/100 ∧
      0 ≤ d*t ∧ d*t ≤ 142/100 := by
  have v := g.yaw
  have b := g.stop
  have c := g.low
  have r := g.high
  have j : 0 < left L u ∧ left L u ≤ 2 := by
    unfold left; constructor <;> linarith [g.pos,g.short,g.long,g.small]
  have k : 15/10 < right L u := by unfold right; linarith [g.long,g.small]
  exact ⟨by nlinarith,by nlinarith [j.1,j.2],by nlinarith [g.norm],by nlinarith,by nlinarith⟩

theorem spans (g : Data t p q L u d s) (i : bar a h) :
    0 ≤ X t L u d a h ∧ X t L u d a h ≤ 6 ∧
    0 ≤ Y t L u d a h ∧ Y t L u d a h ≤ 8 ∧
    0 ≤ Z p q a h ∧ Z p q a h ≤ 1 := by
  obtain ⟨⟨j,k⟩,m,n,_⟩ := i
  have ht := g.yaw
  have f : 0 ≤ floorGap t (left L u) d := le_max_left _ _
  have w : 0 ≤ floorGap t (left L u) d + (left L u*t-d) :=
    by linarith only [show d-left L u*t ≤ floorGap t (left L u) d from le_max_right _ _]
  have z : floorGap t (left L u) d ≤ 142/100 := by
    have r : 0 ≤ left L u := by unfold left; linarith [g.long,g.pos]
    exact max_le (by norm_num) (by nlinarith [g.high])
  have l : 0 ≤ L := by linarith [g.long]
  have o := along g
  have b : 0 ≤ a := by linarith
  have r : a ≤ 1 := by linarith
  have y : 0 ≤ 1-h := by linarith
  have v : 0 ≤ t*L := mul_nonneg ht l
  unfold X Y Z
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have e := mul_nonneg j o.1.le
    unfold right at e
    linarith only [e,mul_le_mul_of_nonneg_right n l]
  · linarith only [mul_nonneg b l,mul_nonneg j (add_nonneg g.pos o.2.2.2.1),g.short]
  · have e := mul_nonneg j w
    unfold left at e ⊢
    unfold left at f
    linarith only [e,mul_nonneg y f,mul_le_mul_of_nonneg_right m v]
  · have e := mul_le_mul_of_nonneg_right r v
    have a₁ : t*L ≤ 5745/1000 := by nlinarith [g.stop,g.short]
    have a₂ : h*u*t ≤ 18/100 := by
      have b₁ := mul_le_mul_of_nonneg_right k g.pos
      nlinarith [g.stop,g.small,mul_nonneg j g.pos]
    linarith only [z,e,a₁,a₂,mul_nonneg j (show 0 ≤ d by linarith [g.low])]
  · exact add_nonneg (mul_nonneg (by linarith) g.up) (mul_nonneg j g.roll)
  · linarith only [mul_le_mul_of_nonneg_right m g.up,
      mul_le_mul_of_nonneg_left g.slab j,mul_le_mul_of_nonneg_left g.cap y]

theorem legal (g : Data t p q L u d s) (pass : Gates t s L (left L u) (right L u) d)
    (i : bar a h) :
    fits s (X t L u d a h) (Y t L u d a h) (Z p q a h) 0 := by
  obtain ⟨x,v,y,w,z,f⟩ := spans g i
  obtain ⟨⟨j,k⟩,_,_,case⟩ := i
  obtain ⟨b,m,n⟩ := pass
  obtain ⟨den,diag,_⟩ := along g
  have o := g.one
  simp only [fits,zero_mul,sub_zero,one_mul]
  refine ⟨x,by linarith,y,by linarith,z,f,?_⟩
  rcases case with rfl|rfl|rfl
  · right
    unfold Y
    have e : floorGap t (left L u) d + (left L u*t-d) ≤ s := by
      unfold floorGap
      rcases le_total 0 (d-left L u*t) with a|a
      · rw [max_eq_right a]; linarith
      · rw [max_eq_left a]; linarith
    have r := mul_le_mul_of_nonneg_left e j
    have u₁ := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-h)
    unfold left at r u₁ ⊢
    linarith only [r,u₁]
  · by_cases v : X t L u d a 1 ≤ s
    · exact Or.inl v
    right
    have u₁ := mul_le_mul_of_nonneg_left (le_of_not_ge v) g.yaw
    unfold X at u₁
    unfold Y
    linarith only [u₁,m]
  · by_cases v : X t L u d (1-5/16*h) h ≤ s
    · exact Or.inl v
    right
    apply le_of_mul_le_mul_right _ den
    have b₁ : 0 ≤ right L u*t+d := by nlinarith [g.yaw,g.low,(along g).2.2.2.1]
    have r := mul_le_mul_of_nonneg_right (le_of_not_ge v) b₁
    unfold X right at r
    unfold right at n
    unfold Y right
    linarith only [r,n]

#print axioms along
#print axioms spans
#print axioms legal

end
end OrourkeSofa.Remote.RailWalls
