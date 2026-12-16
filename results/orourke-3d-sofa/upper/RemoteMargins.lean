import RemoteRigidTube

/-!
# Clearance at short gaps

The effective clear length increases when a uniform coordinate margin
is required. At four, a sufficiently large margin already puts the
effective problem in the range of the distant series.
-/

namespace OrourkeSofa.Remote.Margins

open Set Limit Clearance Distant Compression Opposition Transfer
noncomputable section

variable {M L r w v : ℝ} {B : Set P}

def lengthAt (M r : ℝ) := (M+2*r)/(1-2*r)
def valueAt (M : ℝ) := sSup (physicalVolumes M)

theorem image (hm : 0 < M) (hr : 0 ≤ r) (hs : r < 1/2) :
    volumesAt M r = (fun x => (1-2*r)^3*x) '' physicalVolumes (lengthAt M r) :=
  volume_image_pos hm hr (by linarith) rfl (mul_div_cancel₀ _ (by linarith))

theorem length_increases (hm : 0 < M) (hr : 0 ≤ r) (hs : r < 1/2) :
    M ≤ lengthAt M r := by
  apply (le_div_iff₀ (by linarith : 0 < 1-2*r)).mpr
  nlinarith

theorem length_test (hs : r < 1/2) :
    16/3 ≤ lengthAt M r ↔ 16 ≤ 3*M+38*r := by
  rw [lengthAt,le_div_iff₀ (by linarith : 0 < 1-2*r)]
  constructor <;> intro h <;> linarith

/-- The original supremum and its unresolved endpoint appear together. -/
def exactCost (M r : ℝ) : Prop :=
  volumesAt M r = (fun x => (1-2*r)^3*x) '' physicalVolumes 6 ∧
  IsLUB (volumesAt M r) ((1-2*r)^3*V) ∧
  ((1-2*r)^3*V ∈ volumesAt M r ↔ V ∈ physicalVolumes 6)

theorem exact_of_equal (hm : 0 < M) (hr : 0 ≤ r) (hs : r < 1/2)
    (eq : physicalVolumes (lengthAt M r) = physicalVolumes 6) : exactCost M r := by
  have h : volumesAt M r = volumesAt 6 r := by
    rw [image hm hr hs,eq,protected_volumes le_rfl hr hs]
  unfold exactCost
  rw [h]
  exact ⟨protected_volumes le_rfl hr hs,protected_lub le_rfl hr hs,
    protected_attainment le_rfl hr hs⟩

theorem exact_series (hm : 0 < M) (hr : 0 ≤ r) (hs : r < 1/2)
    (long : Real.sqrt 33*(1-2*r) ≤ M+2*r) : exactCost M r :=
  exact_of_equal hm hr hs (RigidTube.equal_class ((le_div_iff₀ (by linarith : 0 < 1-2*r)).mpr long))

/-- The two explicit inputs for the stronger range are supplied by the
large-diameter argument and the lower witness in REMOTE_SEPARATION.md. -/
theorem exact_with_cut (hm : 0 < M) (hr : 0 ≤ r) (hs : r < 1/2)
    (long : 16 ≤ 3*M+38*r) (floor : 481/250 ≤ V)
    (cut : ∀ N : ℝ, 16/3 ≤ N → ConnectedCut N (481/250)) : exactCost M r := by
  have hl := (length_test hs).mpr long
  have hn : Real.sqrt 33-2 ≤ lengthAt M r := by linarith [gap_length (le_refl (6:ℝ))]
  exact exact_of_equal hm hr hs (all_volumes hn floor (cut _ hl)).1

theorem four (hr : 2/19 ≤ r) (hs : r < 1/2) (floor : 481/250 ≤ V)
    (cut : ∀ N : ℝ, 16/3 ≤ N → ConnectedCut N (481/250)) : exactCost 4 r :=
  exact_with_cut (by norm_num) (by linarith) hs (by linarith) floor cut

theorem critical_four (floor : 481/250 ≤ V)
    (cut : ∀ N : ℝ, 16/3 ≤ N → ConnectedCut N (481/250)) :
    IsLUB (volumesAt 4 (2/19)) ((15/19)^3*V) ∧
      ((15/19)^3*V ∈ volumesAt 4 (2/19) ↔ V ∈ physicalVolumes 6) := by
  have h := (four le_rfl (by norm_num) floor cut).2
  rwa [show (1:ℝ)-2*(2/19) = 15/19 by norm_num] at h

theorem at_same_length (target : Real.sqrt 33-2 ≤ M) (hr : 0 ≤ r) (hs : r < 1/2)
    (hv : v ∈ volumesAt M r) : v ≤ (1-2*r)^3*valueAt M := by
  have hm := (room_of_target target le_rfl).1
  rw [image hm hr hs] at hv
  obtain ⟨x,hx,rfl⟩ := hv
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bounded hm) (smaller_gap target (length_increases hm hr hs) hx))
    (pow_pos (by linarith : 0 < 1-2*r) 3).le

theorem open_of_stable (hm : 0 < M)
    (eq : ∀ L : ℝ, M ≤ L → physicalVolumes L = physicalVolumes 6) :
    openVolumes M = Ico 0 V := by
  rw [open_iff_robust hm,show Ico 0 V = robustVolumes 6 from (robust_interval le_rfl).symm]
  have same (r : ℝ) (hr : 0 < r) (hs : r < 1/2) : volumesAt M r = volumesAt 6 r := by
    rw [image hm hr.le hs,eq _ (length_increases hm hr.le hs),protected_volumes le_rfl hr.le hs]
  ext v
  constructor
  · rintro ⟨r,hr,hs,hv⟩
    exact ⟨r,hr,hs,(same r hr hs) ▸ hv⟩
  · rintro ⟨r,hr,hs,hv⟩
    exact ⟨r,hr,hs,(same r hr hs).symm ▸ hv⟩

theorem open_at_endpoint (hm : Real.sqrt 33 ≤ M) : openVolumes M = Ico 0 V :=
  open_of_stable (by linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 33 by norm_num)])
    (fun _ h => RigidTube.equal_class (hm.trans h))

theorem open_of_cut (hm : 16/3 ≤ M) (floor : 481/250 ≤ V)
    (cut : ∀ N : ℝ, 16/3 ≤ N → ConnectedCut N (481/250)) : openVolumes M = Ico 0 V :=
  open_of_stable (by linarith) (fun L h =>
    (all_volumes (by linarith [gap_length (le_refl (6:ℝ))]) floor (cut L (hm.trans h))).1)

#print axioms image
#print axioms length_increases
#print axioms length_test
#print axioms exact_of_equal
#print axioms exact_series
#print axioms exact_with_cut
#print axioms four
#print axioms critical_four
#print axioms at_same_length
#print axioms open_of_stable
#print axioms open_at_endpoint
#print axioms open_of_cut

end
end OrourkeSofa.Remote.Margins
