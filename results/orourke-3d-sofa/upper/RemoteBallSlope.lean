import RemoteBallFill
import RemoteReserve
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Refilling after a change of clear length

The cube root of normalized volume falls at least as fast as the
inscribed-ball comparison, even across the one-sided envelopes.
-/

namespace OrourkeSofa.Remote.BallSlope

open Set Filter Topology Limit Clearance Distant Margins Modulus RateTable BallFill
open LeftLimit
noncomputable section

variable {M L a b v w : ℝ} {B : Set P}

theorem scaled (hc : IsCompact B) (hw : 0 < w) :
    root (vol (copyAt w B)) = w * root (vol B) := by
  rw [copy_volume hc hw,BoxSum.times (pow_nonneg hw.le _) (BoxSum.nonneg _)]
  have e : root (w^3) = w := le_antisymm
    (Modulus.compare (BoxSum.pos (by positivity)) (by rw [cube (by positivity)]))
    (Modulus.compare hw.le (by rw [cube (by positivity)]))
  rw [e]

theorem refill (hm : 0 < M) (hw : 0 < w) (h : w ≤ 1)
    (eq : w*(L+1) = M+1) (hv : v ∈ physicalVolumes L) :
    w*root v+(1-w)*beta ≤ val M := by
  obtain ⟨B,c,k,p,rfl⟩ := hv
  have hr : 0 ≤ (1-w)/2 := by linarith
  have q := insert_margin_pos hm hr hw (by linarith) (L:=L) (by linarith) p
  obtain ⟨a,b⟩ := BallFill.witness (copy_compact c w) (copy_connected k w) hr q
  rw [scaled c hw,show 2*((1-w)/2) = 1-w by ring] at b
  exact b.trans (BoxSum.mono (BoxSum.nonneg _) (le_csSup (Transfer.bounded hm) a))

theorem gain (hm : 0 < M) (e : M ≤ L) (hw : 0 < w) (eq : w*(L+1) = M+1) :
    w*val L+(1-w)*beta ≤ val M := by
  have hl := hm.trans_le e
  have h : w ≤ 1 := le_of_mul_le_mul_right (by linarith : w*(L+1) ≤ 1*(L+1)) (by linarith)
  let Q := (val M-(1-w)*beta)/w
  have ub (v) (hv : v ∈ physicalVolumes L) : root v ≤ Q :=
    (le_div_iff₀ hw).mpr (by linarith only [refill hm hw h eq hv])
  have hi : valueAt L ≤ Q^3 := by
    apply csSup_le (RightLimit.nonempty hl)
    rintro _ ⟨A,c,k,p,rfl⟩
    have a := BoxSum.nonneg A
    have z := pow_le_pow_left₀ (BoxSum.pos a) (ub _ ⟨A,c,k,p,rfl⟩) 3
    rwa [cube a] at z
  have b : val L ≤ Q := Modulus.compare (val_pos hl).le (by
    rw [val,cube (RightLimit.positive hl).le]
    exact hi)
  linarith only [(le_div_iff₀ hw).mp b]

theorem decrease (hm : 0 < M) (e : M ≤ L) :
    beta*(coord L-coord M) ≤ height M-height L := by
  have hl := hm.trans_le e
  have a := gain hm e (by positivity : 0 < (M+1)/(L+1))
    (div_mul_cancel₀ _ (by linarith))
  unfold coord height
  field_simp at a ⊢
  linarith only [a]

theorem floor_value (hm : 0 < M) : beta ≤ val M := by
  have t : Tendsto (fun L : ℝ => L+1) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_right zero_le_one) tendsto_id
  have l : Tendsto (fun L => (1-(M+1)/(L+1))*beta) atTop (𝓝 beta) := by
    simpa only [sub_zero,one_mul] using
      ((t.const_div_atTop (M+1)).const_sub 1).mul_const beta
  apply le_of_tendsto l
  filter_upwards [eventually_ge_atTop M] with L e
  have hl := hm.trans_le e
  have hw : 0 < (M+1)/(L+1) := by positivity
  exact (le_add_of_nonneg_left (mul_nonneg hw.le (val_pos hl).le)).trans
    (gain hm e hw (div_mul_cancel₀ _ (by linarith)))

theorem to_end (hm : 0 < M) : beta*(1-coord M) ≤ height M := by
  rw [center hm,mul_comm beta]
  exact mul_le_mul_of_nonneg_left (floor_value hm) (sub_nonneg.mpr (RateTable.range hm).2.le)

theorem modulus (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a ≤ b) :
    0 ≤ inverse a-inverse b ∧ beta*(inverse a-inverse b) ≤ b-a := by
  rcases hb.eq_or_lt with k|k
  · rw [le_antisymm e (k.symm.le.trans ha)]
    simp
  exact modulus_of_bound decrease to_end ha k e

theorem rational_constant (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a ≤ b) :
    inverse a-inverse b ≤ 5/4*(b-a) := by
  obtain ⟨h,g⟩ := modulus ha hb e
  linarith only [g,mul_le_mul_of_nonneg_right BallFill.lower h]

def reserve (M a : ℝ) := ((M+1)*inverse (a/(M+1))-M)/2

theorem reserve_eq (hm : 0 < M) (ha : 0 < a) :
    reserve M a = Reserve.radius M (a^3/(M+1)^3) := by
  have p : 0 < a/(M+1) := by positivity
  rw [reserve,inverse,ite_eq_right p.ne',div_pow,Lookup.cutoff,coord,Reserve.radius]
  have h := Frontier.nonneg (show 0 < a^3/(M+1)^3 by positivity)
  field_simp
  ring

theorem tolerance (hm : 0 < M) (ha : 0 ≤ a) (e : a ≤ b) :
    0 ≤ reserve M a-reserve M b ∧ 2*beta*(reserve M a-reserve M b) ≤ b-a := by
  have p : 0 < M+1 := by linarith
  obtain ⟨h,g⟩ := modulus (div_nonneg ha p.le) (div_nonneg (ha.trans e) p.le)
    (div_le_div_of_nonneg_right e p.le)
  rw [← sub_div,le_div_iff₀ p] at g
  unfold reserve
  constructor <;> linarith only [g,mul_nonneg p.le h]

/-- Removing the inscribed-ball contribution leaves an antitone function. -/
def surplus (M v : ℝ) := (root v-beta)/(M+1)

theorem order (hm : 0 < M) (e : M ≤ L) :
    surplus L (valueAt L) ≤ surplus M (valueAt M) := by
  have hl := hm.trans_le e
  have h := gain hm e (by positivity : 0 < (M+1)/(L+1))
    (div_mul_cancel₀ _ (by linarith))
  unfold surplus
  unfold val at h
  field_simp at h ⊢
  linarith only [h]

theorem limit {F : Filter ℝ} (hm : 0 < M) (x : Tendsto id F (𝓝 M))
    (h : Tendsto valueAt F (𝓝 v)) :
    Tendsto (fun L => surplus L (valueAt L)) F (𝓝 (surplus M v)) := by
  have f : Continuous root := Real.continuous_rpow_const (by positivity)
  exact (((f.tendsto v).comp h).sub_const beta).div (x.add_const 1) (by linarith)

theorem separated (hm : 0 < M) (e : M < L) :
    surplus L (relaxedAt L) ≤ surplus M (openAt M) := by
  have hl := hm.trans e
  have lo := limit hm (tendsto_id.mono_left nhdsWithin_le_nhds) (RightLimit.right_limit hm)
  have hi := limit hl (tendsto_id.mono_left nhdsWithin_le_nhds) (LeftLimit.maximum hl).2
  apply ge_of_tendsto lo
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)] with m a b
  apply le_of_tendsto hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds b)] with l d
  exact order (hm.trans a) (le_of_lt d)

theorem envelopes (hm : 0 < M) (e : M < L) (hw : w = (M+1)/(L+1)) :
    w*root (relaxedAt L)+(1-w)*beta ≤ root (openAt M) := by
  have hl := hm.trans e
  have h := separated hm e
  unfold surplus at h
  rw [hw]
  field_simp at h ⊢
  linarith only [h]

#print axioms scaled
#print axioms refill
#print axioms gain
#print axioms decrease
#print axioms floor_value
#print axioms to_end
#print axioms modulus
#print axioms rational_constant
#print axioms reserve_eq
#print axioms tolerance
#print axioms order
#print axioms limit
#print axioms separated
#print axioms envelopes

end
end OrourkeSofa.Remote.BallSlope
