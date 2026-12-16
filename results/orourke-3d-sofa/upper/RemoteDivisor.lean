import ConjectureLab.Orourke.RemoteSeries

/-!
# Projection to any divisor of the resolution

Subtract the child mesh size from the parent mesh size. The difference
controls the two center displacements, so the wall allowances telescope.
-/

namespace OrourkeSofa.Remote.Divisor

open Set RemoteGraph Discrete

noncomputable section

variable {k n d : ℕ}

def gap (k n : ℕ) := step n - step (k*n)

theorem nonneg (hk : 0 < k) (hn : 0 < n) : 0 ≤ gap k n := by
  apply sub_nonneg.mpr
  unfold step
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left n hk)

theorem index (hk : 0 < k) {N : ℕ} (h : N = k*n) (i : Fin N) : i.val/k < n := by
  rw [Nat.div_lt_iff_lt_mul hk,Nat.mul_comm]
  exact h ▸ i.isLt

theorem intervals (hk : 0 < k) (hd : 0 < d) (i : ℕ) :
    leftEnd d (i/k) ≤ leftEnd (k*d) i ∧ rightEnd (k*d) i ≤ rightEnd d (i/k) ∧
    |middle d (i/k) - middle (k*d) i| ≤ gap k d/2 := by
  have a : (k:ℝ) * ((i/k : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.mul_div_le i k
  have b : (i:ℝ) + 1 ≤ (k:ℝ) * (((i/k : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show i + 1 ≤ k * (i/k + 1) by
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mod_lt i hk
      have := Nat.mod_add_div i k
      omega)
  unfold leftEnd rightEnd middle gap step
  rw [abs_le]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

def coarse (hk : 0 < k) (i : Index (k*n)) : Index n := fun j =>
  ⟨(i j).val/k,index hk (by ring) (i j)⟩

theorem material_part (hk : 0 < k) (hn : 0 < n) (i : Index (k*n)) :
    cubeAt (k*n) i ⊆ cubeAt n (coarse hk i) :=
  fun _ hp => ⟨fun j => (intervals hk hn (i j)).1.trans (hp.1 j),
    fun j => (hp.2 j).trans (intervals hk hn (i j)).2.1⟩

theorem material_center (hk : 0 < k) (hn : 0 < n) (i : Index (k*n)) :
    Near (siteAt (coarse hk i)) (siteAt i) (gap k n/2) :=
  fun j => (intervals hk hn (i j)).2.2

theorem children (hk : 0 < k) (S : Set (Index (k*n))) :
    S.ncard ≤ k^3 * (coarse hk '' S).ncard := by
  let H := (coarse hk '' S) ×ˢ (univ : Set (Fin 3 → Fin k))
  let digit := fun (i : Index (k*n)) (j : Fin 3) => (⟨(i j).val%k, Nat.mod_lt _ hk⟩ : Fin k)
  have inj : Function.Injective (fun i : Index (k*n) => (coarse hk i,digit i)) := by
    intro i j he
    have h := congr_arg Prod.fst he
    have g := congr_arg Prod.snd he
    funext t
    apply Fin.ext
    have a : (i t).val/k = (j t).val/k := congr_arg Fin.val (congr_fun h t)
    have b : (i t).val%k = (j t).val%k := congr_arg Fin.val (congr_fun g t)
    exact (Nat.mod_add_div _ k).symm.trans (by rw [a,b,Nat.mod_add_div])
  have h : S.ncard ≤ H.ncard := ncard_le_ncard_of_injOn _
    (fun i hi => ⟨mem_image_of_mem (coarse hk) hi,mem_univ _⟩) inj.injOn
  simpa [H,ncard_prod,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Nat.mul_comm] using h

def project (hk : 0 < k) (j : Facet (k*n)) : Facet n :=
  (j.1,j.2.1,fun a => ⟨(j.2.2 a).val/k,index hk (by ring) (j.2.2 a)⟩)

theorem cell (hk : 0 < k) (hn : 0 < n) (j : Facet (k*n)) :
    facetCell j ⊆ facetCell (project hk j) := by
  intro q hq
  have h (a : Fin 4) := intervals hk (show 0 < 40*n by positivity) (j.2.2 a).val
  have hd : 40*(k*n) = k*(40*n) := by ring
  constructor
  · intro a
    refine le_trans ?_ (hq.1 a)
    unfold project
    by_cases ha : a = j.1
    · simp [faceVec,ha]
    · simp only [faceVec,ite_eq_right ha,hd]
      exact sub_le_sub_right (h a).1 1
  · intro a
    refine le_trans (hq.2 a) ?_
    unfold project
    by_cases ha : a = j.1
    · simp [faceVec,ha]
    · simp only [faceVec,ite_eq_right ha,hd]
      exact sub_le_sub_right (h a).2.1 1

theorem center (hk : 0 < k) (hn : 0 < n) (j : Facet (k*n)) :
    ‖quat (facetCenter (project hk j)) - quat (facetCenter j)‖ ≤
      gap k n * Real.sqrt 3 / 80 := by
  let q := facetCenter (project hk j)
  let r := facetCenter j
  have hz : (q j.1 - r j.1)^2 = 0 := by simp [q,r,facetCenter,faceVec,project]
  have hp := nonneg hk hn
  have hs (a : Fin 4) : (q a - r a)^2 ≤ (gap k n/80)^2 := by
    apply sq_coord
    by_cases ha : a = j.1
    · simp [q,r,facetCenter,faceVec,project,ha]
      positivity
    simp only [q,r,project,facetCenter,faceVec,ite_eq_right ha]
    rw [sub_sub_sub_cancel_right,show 40*(k*n) = k*(40*n) by ring]
    have eq : gap k (40*n)/2 = gap k n/80 := by unfold gap step; push_cast; ring
    rw [← eq]
    exact (intervals hk (by positivity) _).2.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [qnorm,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change (q 0-r 0)^2 + (q 1-r 1)^2 + (q 2-r 2)^2 + (q 3-r 3)^2 ≤ gap k n^2*3/80^2
  generalize j.1 = a at hz
  fin_cases a <;> linarith! [hs 0,hs 1,hs 2,hs 3]

variable (hk : 0 < k) (hn : 0 < n) {S : Set (Index (k*n))}

theorem linked (hs : (material (Nat.mul_pos hk hn)).linked S) :
    (material hn).linked (coarse hk '' S) := by
  let f : S → (coarse hk '' S) := fun i => ⟨coarse hk i.val,mem_image_of_mem _ i.property⟩
  refine ⟨hs.1.image _,?_⟩
  rintro ⟨_,i,hi,rfl⟩ ⟨_,j,hj,rfl⟩
  exact parent_walk (fun i : S => (material (Nat.mul_pos hk hn)).cube i)
    (fun i : (coarse hk '' S) => (material hn).cube i) f (fun i => material_part hk hn i.val)
    (hs.2 ⟨i,hi⟩ ⟨j,hj⟩)

set_option maxHeartbeats 800000 in
theorem tests (S : Set (Index (k*n))) (j : Facet (k*n)) :
    (∀ l, accepts l (tol (k*n)) (facetCenter j) ((material (Nat.mul_pos hk hn)).sites S) →
      accepts l (tol n) (facetCenter (project hk j)) ((material hn).sites (coarse hk '' S))) ∧
    (tall (tol (k*n)) (facetCenter j) ((material (Nat.mul_pos hk hn)).sites S) →
      tall (tol n) (facetCenter (project hk j)) ((material hn).sites (coarse hk '' S))) := by
  have pick (i : (coarse hk '' S)) : ∃ t : S, coarse hk t.val = i.val := by
    obtain ⟨t,ht,he⟩ := i.property
    exact ⟨⟨t,ht⟩,he⟩
  choose f hf using pick
  have hc : ∀ i, Near ((material hn).sites (coarse hk '' S) i)
      ((material (Nat.mul_pos hk hn)).sites S (f i)) (gap k n/2) := by
    intro i
    change Near (siteAt i.val) (siteAt (f i).val) _
    rw [← hf i]
    exact material_center hk hn (f i).val
  have h := transfer (a:=(material (Nat.mul_pos hk hn)).sites S)
    (b:=(material hn).sites (coarse hk '' S)) (w:=tol (k*n)) f (nonneg hk hn)
    (facet_inside hn _ (facet_marked (project hk j)))
    (facet_inside (Nat.mul_pos hk hn) _ (facet_marked j))
    (center hk hn j) (fun i => cube_inside (Nat.mul_pos hk hn) i.val (cube_marked i.val)) hc
  rwa [show tol (k*n)+2*gap k n = tol n by unfold tol gap; ring] at h

theorem descent (h : accepted (Nat.mul_pos hk hn) S) :
    accepted hn (coarse hk '' S) := by
  obtain ⟨hs,a,b,ha,h₀,hb,h₁,hw⟩ := h
  let m := Nat.mul_pos hk hn
  let f : Node (material m) (orientations m) S →
      Node (material hn) (orientations hn) (coarse hk '' S) :=
    fun v => ⟨(v.val.1,project hk v.val.2),(tests hk hn S v.val.2).1 _ v.property⟩
  exact ⟨linked hk hn hs,f a,f b,ha,cell hk hn a.val.2 h₀,hb,
    (tests hk hn S b.val.2).2 h₁,
    parent_walk (patch (material m) (orientations m))
      (patch (material hn) (orientations hn)) f (fun v => cell hk hn v.val.2) hw⟩

include hk hn in
theorem coefficient_bound : coefficient (k*n) ≤ k^3 * coefficient n := by
  rw [integer_count (Nat.mul_pos hk hn),integer_count hn]
  obtain ⟨S,hs,e⟩ := realize (material (Nat.mul_pos hk hn)) (orientations (Nat.mul_pos hk hn))
  have h := le_best (material hn) (orientations hn) (descent hk hn hs)
  exact e.ge.trans ((children hk S).trans (Nat.mul_le_mul_left _ h))

#print axioms nonneg
#print axioms index
#print axioms intervals
#print axioms material_part
#print axioms material_center
#print axioms children
#print axioms cell
#print axioms center
#print axioms linked
#print axioms tests
#print axioms descent
#print axioms coefficient_bound

end
end OrourkeSofa.Remote.Divisor
