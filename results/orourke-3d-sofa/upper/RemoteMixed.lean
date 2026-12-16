import RemoteGapDivisor

/-!
# The two volume series on arbitrary chains of multiples

The factors may vary between levels. The normalized upper sums
decrease, and a finite prefix needs only the last coefficient.
-/

namespace OrourkeSofa.Remote.Mixed

open Set Filter Topology Discrete GapCount

def deficit (c r k : ℕ → ℕ) (i : ℕ) := k i ^ 3 * c (r i) - c (r (i+1))

noncomputable section

def upper (c : ℕ → ℕ) (n : ℕ) := (c n:ℝ) / (n:ℝ)^3
def loss (c r k : ℕ → ℕ) (i : ℕ) := (deficit c r k i:ℝ) / (r (i+1):ℝ)^3

variable {c r k : ℕ → ℕ} {M v : ℝ} {L : ℚ}

structure Chain (r k : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < r i
  factor : ∀ i, 0 < k i
  next : ∀ i, r (i+1) = k i * r i
  grows : Tendsto r atTop atTop

def projects (c : ℕ → ℕ) : Prop :=
  ∀ {a b : ℕ}, 0 < a → 0 < b → c (a*b) ≤ a^3*c b

theorem diff (h : Chain r k) (p : projects c) (i : ℕ) :
    loss c r k i = upper c (r i) - upper c (r (i+1)) := by
  have d := p (h.factor i) (h.pos i)
  have a := h.pos i
  have b := h.factor i
  unfold loss deficit upper
  rw [h.next,Nat.cast_sub d]
  push_cast
  field_simp

theorem prefix_sum (h : Chain r k) (p : projects c) (j : ℕ) :
    ∑ i ∈ Finset.range j, loss c r k i = upper c (r 0) - upper c (r j) := by
  simp_rw [diff h p]
  exact Finset.sum_range_sub' (fun i => upper c (r i)) j

theorem series (h : Chain r k) (p : projects c) (t : Tendsto (upper c) atTop (𝓝 v)) :
    HasSum (loss c r k) (upper c (r 0) - v) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold loss; positivity) _).mpr ?_
  simp_rw [prefix_sum h p]
  exact tendsto_const_nhds.sub (t.comp h.grows)

theorem distant_limit (hm : 6 ≤ M) :
    Tendsto (upper coefficient) atTop (𝓝 (sSup (physicalVolumes M))) := by
  have z : Tendsto (fun n : ℕ => (72:ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have t := tendsto_const_nhds (x := sSup (physicalVolumes M)) (f := (atTop : Filter ℕ))
  have a := t.add z
  rw [add_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t a ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (integer_enclosure hm hn).2.1
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨l,_,e⟩ := integer_enclosure hm hn
  change (coefficient n:ℝ)/(n:ℝ)^3 ≤ sSup (physicalVolumes M)+72/n
  linarith

theorem distant (hm : 6 ≤ M) (h : Chain r k) :
    HasSum (loss coefficient r k) (upper coefficient (r 0) - sSup (physicalVolumes M)) :=
  series h (fun a b => Divisor.coefficient_bound a b) (distant_limit hm)

theorem remainder (hm : 6 ≤ M) (h : Chain r k) (j : ℕ) :
    upper coefficient (r 0) - (∑ i ∈ Finset.range j, loss coefficient r k i) -
      sSup (physicalVolumes M) ∈ Set.Icc 0 (72/(r j:ℝ)) := by
  have p : projects coefficient := fun a b => Divisor.coefficient_bound a b
  rw [prefix_sum h p,sub_sub_cancel]
  obtain ⟨l,u,e⟩ := integer_enclosure hm (h.pos j)
  exact ⟨sub_nonneg.mpr u, (sub_le_sub_left l _).trans e⟩

theorem relaxed (hm : 0 < (L:ℝ)) (h : Chain r k) :
    HasSum (fun i => 8*loss (number L) r k i)
      ((estimate L (r 0):ℝ) - LeftLimit.relaxedAt L) := by
  have p : projects (number L) := fun a b => GapDivisor.count a b hm
  have eq (n : ℕ) : (estimate L n:ℝ) = 8*upper (number L) n := by
    unfold estimate upper
    push_cast
    rfl
  have q := OneSided.to_maximum hm
  simp_rw [eq] at q
  have u : Tendsto (upper (number L)) atTop (𝓝 (LeftLimit.relaxedAt L / 8)) := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)] using q.div_const 8
  have w := (series h p u).mul_left 8
  rwa [mul_sub,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),← eq] at w

theorem geometric {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    Chain (fun i => b^i*a) (fun _ => b) := by
  have h : 0 < b := by omega
  refine ⟨fun i => by positivity,fun _ => h,fun i => by rw [pow_succ',mul_assoc],?_⟩
  exact tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (b^i) ha)
    (tendsto_pow_atTop_atTop_of_one_lt hb)

#print axioms diff
#print axioms prefix_sum
#print axioms series
#print axioms distant_limit
#print axioms distant
#print axioms remainder
#print axioms relaxed
#print axioms geometric

end
end OrourkeSofa.Remote.Mixed
