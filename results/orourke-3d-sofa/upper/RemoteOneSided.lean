import RemoteGapCount

/-!
# Two rational sequences with different one-sided limits

At the requested gap, the integer maximum approaches the relaxed
maximum from above. Two steps to the right give an open passage at
the requested gap, and these volumes approach the open supremum.
Neither sequence is assumed monotone.
-/

namespace OrourkeSofa.Remote.OneSided

open Set Filter Topology Limit Clearance Margins RightLimit LeftLimit Frontier GapCount

def advance (M : ℚ) (n : ℕ) : ℚ := (M+1)*(1+16/(n:ℚ))-1
def score (M : ℚ) (n : ℕ) := estimate M n / (M+1)^3
def witness (M : ℚ) (n : ℕ) := (M+1)^3*score (advance (advance M n) n) n

noncomputable section

variable {n : ℕ} {M : ℚ} {x : ℝ}

theorem cast_score (M : ℚ) (n : ℕ) :
    (score M n : ℝ) = (estimate M n : ℝ) / ((M:ℝ)+1)^3 := by
  unfold score
  push_cast
  rfl

theorem advance_eq (hn : 0 < n) (M : ℚ) :
    (advance M n : ℝ)+1 = ((M:ℝ)+1)*Padded.width n := by
  rw [(Padded.cost hn).1,advance]
  push_cast
  ring

theorem advance_lt (hn : 0 < n) (hm : 0 < (M:ℝ)) :
    (M:ℝ) < (advance M n : ℝ) := by
  have a := lt_mul_of_one_lt_right (show (0:ℝ) < M+1 by positivity) (Padded.cost hn).2
  linarith [advance_eq hn M]

theorem retreat (hn : 0 < n) (M : ℚ) :
    Padded.gap (advance M n) n = M := by
  rw [Padded.gap,advance_eq hn M,mul_div_cancel_right₀ _ (zero_lt_one.trans (Padded.cost hn).2).ne',
    add_sub_cancel_right]

theorem high (hn : 0 < n) (hm : 0 < (M:ℝ)) : leftRate M ≤ (score M n : ℝ) := by
  rw [leftRate,cast_score]
  exact div_le_div_of_nonneg_right (GapCount.upper hn hm) (by positivity)

theorem physical (hn : 0 < n) (hm : 0 < (M:ℝ)) (p : 0 < Padded.gap M n) :
    (Padded.gap M n+1)^3*(score M n:ℝ) ∈ physicalVolumes (Padded.gap M n) := by
  have e : (Padded.gap M n+1)^3*(score M n:ℝ) =
      (Padded.width n)⁻¹ ^ 3 * (estimate M n:ℝ) := by
    rw [Padded.gap,sub_add_cancel,div_eq_inv_mul,mul_pow,mul_assoc,cast_score,
      mul_div_cancel₀ _ (by positivity)]
  rw [e]
  exact GapCount.lower hn hm p

theorem low (hn : 0 < n) (hm : 0 < (M:ℝ)) (p : 0 < Padded.gap M n) :
    (score M n : ℝ) ≤ rate (Padded.gap M n) := by
  rw [rate,le_div_iff₀ (by positivity),mul_comm]
  exact le_csSup (Transfer.bounded p) (physical hn hm p)

theorem step_le (hn : 0 < n) (hm : 0 < (M:ℝ)) :
    (score (advance M n) n:ℝ) ≤ rate M := by
  have e := retreat hn M
  exact (low hn (hm.trans (advance_lt hn hm)) (e.symm ▸ hm : 0 < Padded.gap (advance M n) n)).trans_eq
    (congrArg rate e)

theorem open_witness (hn : 0 < n) (hm : 0 < (M:ℝ)) :
    (witness M n:ℝ) ∈ openVolumes M := by
  let A := advance M n
  have h : (M:ℝ) < (A:ℝ) := advance_lt hn hm
  have p := hm.trans h
  have q : 0 < Padded.gap (advance A n) n := by rwa [retreat hn]
  have f := physical hn (p.trans (advance_lt hn p)) q
  rw [retreat hn] at f
  refine (open_image hm).mpr ⟨A,h,_,f,?_⟩
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by positivity)]
  unfold witness
  push_cast
  rfl

theorem width_limit : Tendsto Padded.width atTop (𝓝 1) := by
  have a : Tendsto (fun n : ℕ => 16/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => 1+16/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add a
  exact b.congr' ((eventually_gt_atTop 0).mono fun n hn => (Padded.cost hn).1.symm)

theorem gap_limit (h : 0 < x) : Tendsto (Padded.gap x) atTop (𝓝[<] x) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun n => (x+1)/Padded.width n-1) atTop (𝓝 x)
    simpa using
      ((tendsto_const_nhds (x:=x+1)).div width_limit one_ne_zero).sub
        (tendsto_const_nhds (x:=(1:ℝ)))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mem_Iio,Padded.gap,sub_lt_iff_lt_add,div_lt_iff₀ (zero_lt_one.trans (Padded.cost hn).2)]
    exact lt_mul_of_one_lt_right (by positivity) (Padded.cost hn).2

theorem next_limit (hm : 0 < (M:ℝ)) :
    Tendsto (fun n => (advance (advance M n) n:ℝ)) atTop (𝓝[>] (M:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have u : Tendsto (fun n => ((M:ℝ)+1)*Padded.width n*Padded.width n-1) atTop (𝓝 (M:ℝ)) := by
      simpa using (((tendsto_const_nhds (x:=(M:ℝ)+1)).mul width_limit).mul width_limit).sub
        (tendsto_const_nhds (x:=(1:ℝ)))
    apply u.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← advance_eq hn M,← advance_eq hn,add_sub_cancel_right]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have a := advance_lt hn hm
    exact a.trans (advance_lt hn (hm.trans a))

theorem upper_limit (hm : 0 < (M:ℝ)) :
    Tendsto (fun n => (score M n:ℝ)) atTop (𝓝 (leftRate M)) := by
  have b := (left_limit hm).comp (gap_limit hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact high hn hm
  · filter_upwards [eventually_gt_atTop 0,
      (tendsto_nhds_of_tendsto_nhdsWithin (gap_limit hm)).eventually (lt_mem_nhds hm)] with n hn p
    exact low hn hm p

theorem lower_limit (hm : 0 < (M:ℝ)) :
    Tendsto (fun n => (score (advance (advance M n) n) n:ℝ)) atTop (𝓝 (rightRate M)) := by
  have anti := strict_rate.antitoneOn.mono (Ioi_subset_Ioi hm.le)
  have t : Tendsto rate (𝓝[>] (M:ℝ)) (𝓝 (rightRate M)) :=
    anti.tendsto_nhdsGT ⟨_,bounded_rate hm⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (t.comp (next_limit hm)) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have a := hm.trans (advance_lt hn hm)
    have b := a.trans (advance_lt hn a)
    exact (between b).2.trans (high hn b)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have a := advance_lt hn hm
    exact (step_le hn (hm.trans a)).trans (rate_below hm a).le

theorem to_maximum (hm : 0 < (M:ℝ)) :
    Tendsto (fun n => (estimate M n:ℝ)) atTop (𝓝 (relaxedAt M)) := by
  have t := (tendsto_const_nhds (x:=((M:ℝ)+1)^3)).mul (upper_limit hm)
  simpa only [leftRate,cast_score,mul_div_cancel₀ _ (by positivity : ((M:ℝ)+1)^3 ≠ 0)] using t

theorem to_open (hm : 0 < (M:ℝ)) :
    Tendsto (fun n => (witness M n:ℝ)) atTop (𝓝 (openAt M)) := by
  rw [openAt,open_sup hm]
  have t := (tendsto_const_nhds (x:=((M:ℝ)+1)^3)).mul (lower_limit hm)
  simpa only [witness,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_one] using t

#print axioms cast_score
#print axioms advance_eq
#print axioms advance_lt
#print axioms retreat
#print axioms high
#print axioms physical
#print axioms low
#print axioms step_le
#print axioms open_witness
#print axioms width_limit
#print axioms gap_limit
#print axioms next_limit
#print axioms upper_limit
#print axioms lower_limit
#print axioms to_maximum
#print axioms to_open

end
end OrourkeSofa.Remote.OneSided
