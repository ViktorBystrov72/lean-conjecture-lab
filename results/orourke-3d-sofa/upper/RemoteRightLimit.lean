import RemoteMargins
import Mathlib.Topology.Order.Monotone

/-!
# The open-corridor value is the right limit at every positive gap

Uniform scaling between the two *outer* walls gives strict monotonicity
after normalization by the distance between the arm center lines.
For protected travel that latter normalization gives an exact identity.
-/

namespace OrourkeSofa.Remote.RightLimit

open Set Filter Topology Limit Clearance Distant Opposition Transfer Margins
noncomputable section

variable {M L w r v : ℝ} {B : Set P}

/-- Scale all three coordinates about the origin. The second turn
can move down by more than the scaling of its inner wall requires. -/
theorem contract_passage (hm : 0 < M) (hl : M ≤ L) (hw : 0 < w)
    (he : w*(L+2) = M+2) (pass : travels L B) : travels M (copyAt w B) := by
  have le : w ≤ 1 := le_of_mul_le_mul_right (by linarith : w*(L+2) ≤ 1*(L+2)) (by linarith)
  have up {x : ℝ} (h : x ≤ 1) : w*x+0 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  have lo {x : ℝ} (h : 0 ≤ x) : 0 ≤ w*x+0 := by simpa using mul_nonneg hw.le h
  have far {x : ℝ} (h : L+1 ≤ x) : M+1 ≤ w*x+0 := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  have top {x : ℝ} (h : x ≤ L+2) : w*x+0 ≤ M+2 := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  obtain ⟨g,t,a,b,path⟩ := pass
  refine ⟨extend 0 w g,extend 0 w t,?_,?_,(path.map (extend_cont 0 w).continuousOn).mono ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [extend_at]
    obtain ⟨p,q,s,u,z⟩ := a x hx
    exact ⟨by simpa [Clearance.shift] using mul_nonpos_of_nonneg_of_nonpos hw.le p,
      lo q,up s,lo u,up z⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [extend_at]
    obtain ⟨p,q,s,u,z⟩ := b x hx
    exact ⟨lo p,up q,far s,top u,lo z⟩
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨hu.1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [extend_at,corridor_iff_pos hm]
    obtain ⟨a,b,c,d,e,f⟩ := (corridor_iff_pos (hm.trans_le hl) _).mp (hu.2 x hx)
    exact ⟨up a,lo b,top c,lo d,e.imp lo up,f.imp far up⟩

theorem scale_volume (hm : 0 < M) (hl : M ≤ L) (hv : v ∈ physicalVolumes L) :
    ((M+2)/(L+2))^3*v ∈ physicalVolumes M := by
  obtain ⟨B,hc,hb,pass,rfl⟩ := hv
  have hw : 0 < (M+2)/(L+2) := div_pos (by linarith) (by linarith)
  exact ⟨_,copy_compact hc _,copy_connected hb _,
    contract_passage hm hl hw (div_mul_cancel₀ _ (by linarith)) pass,copy_volume hc hw⟩

theorem positive_witness (hm : 0 < M) : ∃ x ∈ physicalVolumes M, 0 < x := by
  have h : 0 < V := positive_value (M:=6) le_rfl
  have hv : V/2 ∈ physicalVolumes (max 6 M) :=
    (volume_interval (le_max_left _ _)).1 ⟨by linarith,by change V/2 < V; linarith⟩
  exact ⟨_,scale_volume hm (le_max_right _ _) hv,by positivity⟩

theorem nonempty (hm : 0 < M) : (physicalVolumes M).Nonempty := by
  obtain ⟨v,hv,_⟩ := positive_witness hm
  exact ⟨v,hv⟩

theorem positive (hm : 0 < M) : 0 < valueAt M := by
  obtain ⟨v,hv,h⟩ := positive_witness hm
  exact h.trans_le (le_csSup (bounded hm) hv)

theorem normalized_bound (hm : 0 < M) (hl : M ≤ L) :
    ((M+2)/(L+2))^3*valueAt L ≤ valueAt M := by
  have h : 0 < ((M+2)/(L+2))^3 := pow_pos (div_pos (by linarith) (by linarith)) 3
  rw [mul_comm,← le_div_iff₀ h]
  apply csSup_le (nonempty (hm.trans_le hl))
  intro v hv
  rw [le_div_iff₀ h,mul_comm]
  exact le_csSup (bounded hm) (scale_volume hm hl hv)

def rate (M : ℝ) := valueAt M / (M+1)^3

theorem strict_rate : StrictAntiOn rate (Ioi 0) := by
  intro M hm L hl lt
  change 0 < M at hm
  change 0 < L at hl
  have a : (M+1)/(L+1) < (M+2)/(L+2) :=
    (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have b := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ a (by positivity) (by decide : 3 ≠ 0)) (positive hl)
  have e : rate L = ((M+1)/(L+1))^3*valueAt L / (M+1)^3 := by
    unfold rate
    rw [div_pow]
    field_simp
  rw [e]
  exact div_lt_div_of_pos_right (b.trans_le (normalized_bound hm lt.le)) (by positivity)

/-- A strict increase of the effective gap is exactly a positive margin. -/
theorem open_image (hm : 0 < M) :
    v ∈ openVolumes M ↔
      ∃ L : ℝ, M < L ∧ ∃ x ∈ physicalVolumes L, ((M+1)/(L+1))^3*x = v := by
  rw [open_iff_robust hm]
  constructor
  · rintro ⟨r,hr,hs,hv⟩
    have hw : 0 < 1-2*r := by linarith
    have h : M < lengthAt M r := (lt_div_iff₀ hw).mpr (by nlinarith)
    have e : (M+1)/(lengthAt M r+1) = 1-2*r := by
      rw [div_eq_iff (by linarith : lengthAt M r+1 ≠ 0),mul_add,lengthAt,mul_div_cancel₀ _ hw.ne']
      ring
    rw [Margins.image hm hr.le hs] at hv
    obtain ⟨x,hx,hv⟩ := hv
    exact ⟨_,h,x,hx,by rwa [e]⟩
  · rintro ⟨L,h,x,hx,rfl⟩
    let w := (M+1)/(L+1)
    have hw : 0 < w := div_pos (by linarith) (by linarith)
    have hl : w < 1 := (div_lt_one (by linarith : 0 < L+1)).mpr (by linarith)
    have e : w*(L+1) = M+1 := div_mul_cancel₀ _ (by linarith)
    refine ⟨(1-w)/2,by linarith,by linarith,?_⟩
    rw [volume_image_pos hm (show 0 ≤ (1-w)/2 by linarith) hw (by ring)
      (show w*L = M+2*((1-w)/2) by linarith)]
    exact mem_image_of_mem _ hx

def rightRate (M : ℝ) := sSup (rate '' Ioi M)

theorem bounded_rate (hm : 0 < M) : rate M ∈ upperBounds (rate '' Ioi M) := by
  rintro _ ⟨L,hL,rfl⟩
  exact (strict_rate hm (hm.trans hL) hL).le

theorem rate_below (hm : 0 < M) (hl : M < L) : rate L < rightRate M := by
  obtain ⟨N,hn,h⟩ := exists_between hl
  exact (strict_rate (hm.trans hn) (hm.trans hl) h).trans_le
    (le_csSup ⟨_,bounded_rate hm⟩ (mem_image_of_mem rate (show N ∈ Ioi M from hn)))

theorem rate_above (hm : 0 < M) : rightRate M ≤ rate M :=
  csSup_le (nonempty_Ioi.image rate) (bounded_rate hm)

theorem scale_rate (M L : ℝ) :
    ((M+1)/(L+1))^3 * valueAt L = (M+1)^3 * rate L := by
  unfold rate
  rw [div_pow]
  ring

theorem strict_open (hm : 0 < M) (hv : v ∈ openVolumes M) :
    v < (M+1)^3*rightRate M := by
  obtain ⟨L,h,x,hx,rfl⟩ := (open_image hm).mp hv
  have hx' : x ≤ valueAt L := le_csSup (bounded (hm.trans h)) hx
  calc
    _ ≤ ((M+1)/(L+1))^3 * valueAt L :=
      mul_le_mul_of_nonneg_left hx' (pow_pos (div_pos (by linarith) (by linarith)) 3).le
    _ = _ := scale_rate M L
    _ < _ := mul_lt_mul_of_pos_left (rate_below hm h) (by positivity)

theorem open_lub (hm : 0 < M) : IsLUB (openVolumes M) ((M+1)^3*rightRate M) := by
  refine ⟨fun _ h => (strict_open hm h).le,?_⟩
  intro v hv
  have pos : 0 < (M+1)^3 := by positivity
  rw [mul_comm,← le_div_iff₀ pos]
  apply csSup_le (nonempty_Ioi.image rate)
  rintro _ ⟨L,hL,rfl⟩
  have h : M < L := hL
  rw [le_div_iff₀ pos,mul_comm,← scale_rate M L,mul_comm]
  have p : 0 < ((M+1)/(L+1))^3 := pow_pos (div_pos (by linarith) (by linarith)) 3
  rw [← le_div_iff₀ p]
  apply csSup_le (nonempty (hm.trans h))
  intro x hx
  rw [le_div_iff₀ p,mul_comm]
  exact hv ((open_image hm).mpr ⟨L,h,x,hx,rfl⟩)

theorem open_sup (hm : 0 < M) : sSup (openVolumes M) = (M+1)^3*rightRate M := by
  obtain ⟨v,hv⟩ := nonempty (show 0 < M+1 by linarith)
  have h : ((M+1)/(M+1+1))^3*v ∈ openVolumes M :=
    (open_image hm).mpr ⟨M+1,by linarith,v,hv,rfl⟩
  exact (open_lub hm).csSup_eq ⟨_,h⟩

theorem value_rate (hm : 0 < M) : (M+1)^3*rate M = valueAt M :=
  mul_div_cancel₀ _ (by positivity)

theorem right_limit (hm : 0 < M) :
    Tendsto valueAt (𝓝[>] M) (𝓝 (sSup (openVolumes M))) := by
  have anti : AntitoneOn rate (Ioi M) :=
    strict_rate.antitoneOn.mono (Ioi_subset_Ioi hm.le)
  have t : Tendsto rate (𝓝[>] M) (𝓝 (rightRate M)) :=
    anti.tendsto_nhdsGT ⟨_,bounded_rate hm⟩
  have c : Continuous (fun x : ℝ => (x+1)^3) := by fun_prop
  rw [open_sup hm]
  refine ((c.continuousWithinAt (x:=M) (s:=Ioi M)).tendsto.mul t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  exact value_rate (hm.trans hL)

theorem exceptions :
    Set.Countable {M : ℝ | 0 < M ∧ sSup (openVolumes M) ≠ valueAt M} := by
  refine strict_rate.antitoneOn.countable_not_continuousWithinAt.mono ?_
  rintro M ⟨hm,ne⟩
  refine ⟨hm,fun c => ne ?_⟩
  have t : Tendsto rate (𝓝[>] M) (𝓝 (rate M)) :=
    (c.mono (Ioi_subset_Ioi hm.le)).tendsto
  have anti := strict_rate.antitoneOn.mono (Ioi_subset_Ioi hm.le)
  have e : rightRate M = rate M :=
    tendsto_nhds_unique (anti.tendsto_nhdsGT ⟨_,bounded_rate hm⟩) t
  rw [open_sup hm,e,value_rate hm]

theorem strict_loss (hm : 0 < M) (hv : v ∈ openVolumes M) : v < valueAt M := by
  have h := (strict_open hm hv).trans_le
    (mul_le_mul_of_nonneg_left (rate_above hm) (by positivity : 0 ≤ (M+1)^3))
  rwa [value_rate hm] at h

#print axioms contract_passage
#print axioms scale_volume
#print axioms positive_witness
#print axioms nonempty
#print axioms positive
#print axioms normalized_bound
#print axioms strict_rate
#print axioms open_image
#print axioms bounded_rate
#print axioms rate_below
#print axioms rate_above
#print axioms scale_rate
#print axioms strict_open
#print axioms open_lub
#print axioms open_sup
#print axioms value_rate
#print axioms right_limit
#print axioms exceptions
#print axioms strict_loss

end
end OrourkeSofa.Remote.RightLimit
