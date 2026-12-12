module

public import ConjectureLab.Orourke.RemoteIntervals

/-!
# A signed quaternion grid on the boundary of a four-dimensional cube

A cell fixes one coordinate to +1 or -1. Each remaining coordinate
has 80n intervals in [-1,1]. For convenience, the formal indices keep
one ignored slot for the fixed coordinate. The resulting copies have
identical cells and centres.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set

noncomputable section

abbrev Facet (n : ℕ) := Fin 4 × Bool × (Fin 4 → Fin (80*n))

variable {n : ℕ}

def signCoord (b : Bool) : ℝ := if b then 1 else -1

def faceVec (f : ℕ → ℕ → ℝ) (j : Facet n) : Q :=
  fun k => if k = j.1 then signCoord j.2.1 else f (40*n) (j.2.2 k) - 1

def facetCell (j : Facet n) := Icc (faceVec leftEnd j) (faceVec rightEnd j)
def facetCenter (j : Facet n) := faceVec middle j

lemma facet_marked (j : Facet n) : facetCenter j ∈ facetCell j := by
  constructor
  · intro k
    simp only [faceVec,facetCenter]
    split
    · exact le_rfl
    · exact sub_le_sub_right (ends _ _).1 1
  · intro k
    simp only [faceVec,facetCenter]
    split
    · exact le_rfl
    · exact sub_le_sub_right (ends _ _).2 1

lemma facet_extent (hn : 0 < n) : ((80*n : ℕ) : ℝ) / (↑(40*n : ℕ) : ℝ) = 2 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  push_cast
  field_simp
  ring

lemma facet_inside (hn : 0 < n) (j : Facet n) : facetCell j ⊆ face := by
  intro q hq
  have e : q j.1 = signCoord j.2.1 := by
    apply le_antisymm
    · simpa [faceVec] using hq.2 j.1
    · simpa [faceVec] using hq.1 j.1
  have he : |q j.1| = 1 := by rw [e]; simp [signCoord]; split <;> norm_num
  refine ⟨?_,j.1,he⟩
  intro k
  by_cases hk : k = j.1
  · rw [hk,he]
  have h₁ := hq.1 k
  have h₂ := hq.2 k
  simp only [faceVec,ite_eq_right hk] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := ends_bounded (40*n) (j.2.2 k)
  rw [facet_extent hn] at h₄
  rw [abs_le]
  constructor <;> linarith

lemma facet_cover (hn : 0 < n) (q : Q) (hq : q ∈ face) : ∃ j : Facet n, q ∈ facetCell j := by
  obtain ⟨k,hk⟩ := hq.2
  have he : ∃ b, signCoord b = q k := by
    by_cases h : 0 ≤ q k
    · rw [abs_of_nonneg h] at hk
      exact ⟨true,hk.symm⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hk
      exact ⟨false,by change (-1 : ℝ) = q k; linarith⟩
  obtain ⟨b,hb⟩ := he
  have pick (i : Fin 4) : ∃ a : Fin (80*n),
      leftEnd (40*n) a ≤ q i+1 ∧ q i+1 ≤ rightEnd (40*n) a := by
    obtain ⟨_,_⟩ := abs_le.mp (hq.1 i)
    exact ends_cover (by positivity) (by positivity) (by linarith)
      (by rw [facet_extent hn]; linarith)
  choose f hf using pick
  refine ⟨(k,b,f),?_,?_⟩ <;> intro i <;> simp only [faceVec] <;> split
  · next hi => rw [hi,hb]
  · linarith [(hf i).1]
  · next hi => rw [hi,hb]
  · linarith [(hf i).2]

lemma quat_control {q r : Q} (a : Fin 4) (h : q a = r a)
    (hd : ∀ k, |q k - r k| ≤ step (40*n)/2) :
    ‖quat q - quat r‖ ≤ step n * Real.sqrt 3 / 80 := by
  have hs (k : Fin 4) : (q k - r k)^2 ≤ (step n / 80)^2 := by
    apply sq_coord
    have he : step (40*n)/2 = step n/80 := by
      unfold step
      push_cast
      ring
    rw [← he]
    exact hd k
  have hz : (q a - r a)^2 = 0 := by rw [h,sub_self]; norm_num
  have h₀ := step_nonneg n
  apply le_of_sq_le_sq _ (by positivity)
  rw [qnorm,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change (q 0-r 0)^2 + (q 1-r 1)^2 + (q 2-r 2)^2 + (q 3-r 3)^2 ≤ step n^2*3/80^2
  fin_cases a <;> linarith! [hs 0,hs 1,hs 2,hs 3]

lemma facet_radius (j : Facet n) (q : Q) (hq : q ∈ facetCell j) :
    ‖quat q - quat (facetCenter j)‖ ≤ step n * Real.sqrt 3 / 80 := by
  have he : q j.1 = facetCenter j j.1 := by
    have a := hq.1 j.1
    have b := hq.2 j.1
    simp [facetCenter, faceVec] at a b ⊢
    exact le_antisymm b a
  apply quat_control j.1 he
  intro k
  by_cases hk : k = j.1
  · rw [hk,he,sub_self,abs_zero]
    exact div_nonneg (step_nonneg _) (by norm_num)
  have h₁ := hq.1 k
  have h₂ := hq.2 k
  simp only [facetCenter, faceVec, ite_eq_right hk] at h₁ h₂ ⊢
  rw [show q k - (middle (40*n) (j.2.2 k) - 1) = q k+1 - middle (40*n) (j.2.2 k) by ring]
  exact middle_bound (i:=(j.2.2 k).val) (by linarith) (by linarith)

def orientations (hn : 0 < n) : RotationGrid n (Facet n) where
  cell := facetCell
  center := facetCenter
  cover := facet_cover hn
  inside := facet_inside hn
  marked := facet_marked
  radius := facet_radius
  closed := fun _ => isClosed_Icc
  path := fun j => (convex_Icc _ _).isPathConnected ⟨_,facet_marked j⟩

def faceParent (j : Facet (2*n)) : Facet n :=
  (j.1,j.2.1,fun k => ⟨(j.2.2 k).val/2,parent_index (by ring) (j.2.2 k)⟩)

lemma facet_parent (j : Facet (2*n)) : facetCell j ⊆ facetCell (faceParent j) := by
  intro q hq
  have h (k : Fin 4) := ends_parent (j.2.2 k).val (40*n)
  have hd : 40*(2*n) = 2*(40*n) := by ring
  constructor
  · intro k
    refine le_trans ?_ (hq.1 k)
    unfold faceParent
    by_cases hk : k = j.1
    · simp [faceVec,hk]
    · simp only [faceVec,ite_eq_right hk,hd]
      exact sub_le_sub_right (h k).1 1
  · intro k
    refine le_trans (hq.2 k) ?_
    unfold faceParent
    by_cases hk : k = j.1
    · simp [faceVec,hk]
    · simp only [faceVec,ite_eq_right hk,hd]
      exact sub_le_sub_right (h k).2.1 1

lemma center_parent (j : Facet (2*n)) :
    ‖quat (facetCenter (faceParent j)) - quat (facetCenter j)‖ ≤
      step (2*n) * Real.sqrt 3 / 80 := by
  apply quat_control j.1 (by simp [facetCenter,faceVec,faceParent])
  intro k
  unfold faceParent
  by_cases hk : k = j.1
  · simp only [facetCenter, faceVec,ite_eq_left hk,sub_self,abs_zero]
    exact div_nonneg (step_nonneg _) (by norm_num)
  · simp only [facetCenter, faceVec,ite_eq_right hk]
    rw [sub_sub_sub_cancel_right, show 40*(2*n) = 2*(40*n) by ring]
    exact (ends_parent (j.2.2 k) (40*n)).2.2

end
end OrourkeSofa.Remote
