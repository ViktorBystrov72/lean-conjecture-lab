import RemoteLookup
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A global modulus for the inverse, including zero

The compact length coordinate is M/(M+1). In the cube root of the
target rate the inverse is Lipschitz, even where a jump of the direct
problem produces a flat segment. We use the two different comparison
maps on the two sides of the diameter threshold minus two.
-/

namespace OrourkeSofa.Remote.Modulus

open Set Filter Topology Limit Clearance Distant Margins RightLimit Frontier RateTable
noncomputable section

def root (v : ℝ) : ℝ := v ^ ((3:ℝ)⁻¹)
def pivot := Real.sqrt 33 - 2
def slope := root V / (pivot+2)
def val (M : ℝ) := root (valueAt M)
def height (M : ℝ) := val M / (M+1)
def aux (M : ℝ) := val M / (M+2)
def inverse (a : ℝ) := if a = 0 then 1 else Lookup.cutoff (a^3)

variable {M L a b : ℝ}

theorem cube (ha : 0 ≤ a) : (root a)^3 = a := by
  simpa only [Nat.cast_ofNat,root] using
    Real.rpow_inv_natCast_pow ha (by decide : (3:ℕ) ≠ 0)

theorem compare (ha : 0 ≤ a) (h : a^3 ≤ b^3) : a ≤ b := by
  by_contra! e
  rcases le_or_gt 0 b with k|k
  · exact h.not_gt (pow_lt_pow_left₀ e k (by decide))
  · have u : b^3 < 0 := by nlinarith only [mul_neg_of_neg_of_pos k (sq_pos_of_ne_zero k.ne)]
    exact (pow_nonneg ha 3).not_gt (h.trans_lt u)

theorem pivot_pos : 0 < pivot := by
  unfold pivot
  exact sub_pos.mpr (by norm_num [Real.lt_sqrt])

theorem base : 0 < V := positive_value (M:=6) le_rfl

theorem slope_pos : 0 < slope :=
  div_pos (Real.rpow_pos_of_pos base _) (by linarith [pivot_pos])

theorem floor_slope : 1/18 ≤ slope := by
  have lo : 6/((1:ℝ)+4)^3 ≤ V := by
    have a := (Discrete.integer_enclosure (M:=6) le_rfl (n:=1) (by decide)).1
    rw [Discrete.base_count,Discrete.integer_series (M:=6) le_rfl |>.2.1] at a
    simpa [V] using a
  have k : (1:ℝ)/3 ≤ root V := compare (by norm_num) (by rw [cube base.le]; linarith)
  have t : pivot+2 ≤ 6 := by unfold pivot; linarith [gap_length (M:=6) le_rfl]
  exact (le_div_iff₀ (by linarith [pivot_pos] : 0 < pivot+2)).mpr (by linarith)

theorem val_pos (hm : 0 < M) : 0 < val M := Real.rpow_pos_of_pos (positive hm) _

theorem aux_order (hm : 0 < M) (e : M ≤ L) : aux L ≤ aux M := by
  have p := hm.trans_le e
  apply compare (a:=aux L) (div_pos (val_pos p) (by linarith)).le
  rw [aux,aux,div_pow,div_pow,val,val,cube (positive hm).le,cube (positive p).le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have k := normalized_bound hm e
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at k
  linarith only [k]

theorem large (e : pivot ≤ M) : root V ≤ val M := by
  have h := pivot_pos.trans_le e
  exact compare (Real.rpow_pos_of_pos base _).le (by
    rw [val,cube base.le,cube (positive h).le]
    exact Transfer.series_le_sSup e)

theorem val_order (p : pivot ≤ M) (e : M ≤ L) : val L ≤ val M := by
  have h := pivot_pos.trans_le p
  apply compare (val_pos (h.trans_le e)).le
  rw [val,val,cube (positive h).le,cube (positive (h.trans_le e)).le]
  exact Compression.antitone p (p.trans e) e

theorem outer (hm : 0 < M) : height M = (2-coord M)*aux M := by
  unfold height coord aux
  field_simp
  ring

theorem center (hm : 0 < M) : height M = (1-coord M)*val M := by
  unfold height coord
  field_simp
  ring

theorem short (hm : 0 < M) (e : M ≤ L) (p : L ≤ pivot) :
    slope*(coord L-coord M) ≤ height M-height L := by
  have hl := hm.trans_le e
  have h : slope ≤ aux L :=
    (div_le_div_of_nonneg_right (large le_rfl) (by linarith [pivot_pos] : 0 ≤ pivot+2)).trans
      (aux_order hl p)
  have k := (RateTable.order hm.le hl.le).mpr e
  rw [outer hm,outer hl]
  linarith only [mul_le_mul_of_nonneg_left (aux_order hm e)
    (show 0 ≤ 2-coord M by linarith [(RateTable.range hm).2]),
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr k)]

theorem long (p : pivot ≤ M) (e : M ≤ L) :
    slope*(coord L-coord M) ≤ height M-height L := by
  have hm := pivot_pos.trans_le p
  have hl := hm.trans_le e
  have h : slope ≤ val L :=
    (div_le_self (Real.rpow_pos_of_pos base _).le
      (by linarith [pivot_pos] : 1 ≤ pivot+2)).trans (large (p.trans e))
  have k := (RateTable.order hm.le hl.le).mpr e
  rw [center hm,center hl]
  linarith only [mul_le_mul_of_nonneg_left (val_order p e) (sub_nonneg.mpr (RateTable.range hm).2.le),
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr k)]

theorem decrease (hm : 0 < M) (e : M ≤ L) :
    slope*(coord L-coord M) ≤ height M-height L := by
  rcases le_total L pivot with b|b
  · exact short hm e b
  rcases le_total pivot M with a|a
  · exact long a e
  linarith only [short hm a le_rfl,long le_rfl b]

theorem identity (hm : 0 < M) : height M ^ 3 = rate M := by
  rw [height,div_pow,val,cube (positive hm).le,rate]

theorem to_end (hm : 0 < M) : slope*(1-coord M) ≤ height M := by
  have h : slope ≤ val (max M pivot) :=
    (div_le_self (Real.rpow_pos_of_pos base _).le
      (by linarith [pivot_pos] : 1 ≤ pivot+2)).trans (large (le_max_right _ _))
  have p := hm.trans_le (le_max_left M pivot)
  have a := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (RateTable.range p).2.le)
  have e := decrease hm (le_max_left M pivot)
  rw [center p] at e
  linarith only [a,e]

theorem cont (hm : 0 ≤ M) : ContinuousAt coord M :=
  continuousAt_id.div (continuousAt_id.add continuousAt_const) (by
    change M+1 ≠ 0
    linarith)

theorem above (hm : 0 < M) (hb : 0 < b) (e : Frontier.critical (b^3) < M) :
    height M ≤ b := by
  apply compare (a:=height M) (div_pos (val_pos hm) (by linarith)).le
  rw [identity hm]
  exact (between hm).2.trans (lt_of_not_ge
    (mt (closed_type (pow_pos hb 3) hm).mpr e.not_ge)).le

theorem below (hm : 0 < M) (ha : 0 < a) (e : M < Frontier.critical (a^3)) :
    a ≤ height M := by
  apply compare ha.le
  rw [identity hm]
  exact ((open_type (pow_pos ha 3) hm).mp e).le.trans (between hm).1

theorem from_right_of_bound {c : ℝ}
    (dec : ∀ {M L : ℝ}, 0 < M → M ≤ L →
      c*(coord L-coord M) ≤ height M-height L)
    (ha : 0 < a) (hb : 0 < b) (h : Frontier.critical (b^3) < M)
    (k : M < Frontier.critical (a^3)) :
    c*(Lookup.cutoff (a^3)-coord M) ≤ b-a := by
  have p := (nonneg (pow_pos hb 3)).trans_lt h
  have f : ContinuousAt (fun L => c*(coord L-coord M)) (Frontier.critical (a^3)) :=
    continuousAt_const.mul ((cont (nonneg (pow_pos ha 3))).sub continuousAt_const)
  apply le_of_tendsto (f.continuousWithinAt (s:=Iio (Frontier.critical (a^3)))).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds k)] with L l i
  exact (dec p (le_of_lt i)).trans (sub_le_sub (above p hb h) (below (p.trans i) ha l))

theorem modulus_of_bound {c : ℝ}
    (dec : ∀ {M L : ℝ}, 0 < M → M ≤ L →
      c*(coord L-coord M) ≤ height M-height L)
    (last : ∀ {M : ℝ}, 0 < M → c*(1-coord M) ≤ height M)
    (ha : 0 ≤ a) (hb : 0 < b) (e : a ≤ b) :
    0 ≤ inverse a-inverse b ∧ c*(inverse a-inverse b) ≤ b-a := by
  rw [inverse,inverse,ite_eq_right hb.ne']
  have p := nonneg (pow_pos hb 3)
  rcases ha.eq_or_lt with h|h
  · rw [← h,ite_eq_left rfl,sub_zero]
    refine ⟨sub_nonneg.mpr (Lookup.cutoff_range (pow_pos hb 3)).2.le,?_⟩
    have f : ContinuousAt (fun M => c*(1-coord M)) (Frontier.critical (b^3)) :=
      continuousAt_const.mul (continuousAt_const.sub (cont p))
    apply le_of_tendsto (f.continuousWithinAt (s:=Ioi (Frontier.critical (b^3)))).tendsto
    filter_upwards [self_mem_nhdsWithin] with M hM
    exact (last (p.trans_lt hM)).trans (above (p.trans_lt hM) hb hM)
  rw [ite_eq_right h.ne']
  have i : Frontier.critical (b^3) ≤ Frontier.critical (a^3) :=
    Frontier.antitone (pow_pos h 3) (pow_pos hb 3) (pow_le_pow_left₀ ha e 3)
  refine ⟨sub_nonneg.mpr ((RateTable.order p (nonneg (pow_pos h 3))).mpr i),?_⟩
  rcases i.eq_or_lt with r|r
  · rw [Lookup.cutoff,Lookup.cutoff,r,sub_self,mul_zero]
    exact sub_nonneg.mpr e
  have f : ContinuousAt (fun M => c*(Lookup.cutoff (a^3)-coord M)) (Frontier.critical (b^3)) :=
    continuousAt_const.mul (continuousAt_const.sub (cont p))
  apply le_of_tendsto (f.continuousWithinAt (s:=Ioi (Frontier.critical (b^3)))).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r)] with M hM j
  exact from_right_of_bound dec h hb hM j

theorem from_right (ha : 0 < a) (hb : 0 < b) (h : Frontier.critical (b^3) < M)
    (k : M < Frontier.critical (a^3)) :
    slope*(Lookup.cutoff (a^3)-coord M) ≤ b-a :=
  from_right_of_bound decrease ha hb h k

theorem modulus (ha : 0 ≤ a) (hb : 0 < b) (e : a ≤ b) :
    0 ≤ inverse a-inverse b ∧ slope*(inverse a-inverse b) ≤ b-a :=
  modulus_of_bound decrease to_end ha hb e

theorem rational_constant (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a ≤ b) :
    inverse a-inverse b ≤ 18*(b-a) := by
  rcases hb.eq_or_lt with z|k
  · rw [le_antisymm e (z.symm.le.trans ha)]
    simp
  obtain ⟨h,g⟩ := modulus ha k e
  linarith only [g,mul_le_mul_of_nonneg_right floor_slope h]

#print axioms cube
#print axioms compare
#print axioms pivot_pos
#print axioms base
#print axioms slope_pos
#print axioms floor_slope
#print axioms val_pos
#print axioms aux_order
#print axioms large
#print axioms val_order
#print axioms outer
#print axioms center
#print axioms short
#print axioms long
#print axioms decrease
#print axioms identity
#print axioms to_end
#print axioms cont
#print axioms above
#print axioms below
#print axioms from_right_of_bound
#print axioms modulus_of_bound
#print axioms from_right
#print axioms modulus
#print axioms rational_constant

end
end OrourkeSofa.Remote.Modulus
