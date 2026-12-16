import RemoteTimedCode
import RemoteOneSided

/-!
# Finite tests for ordinary passage at a rational gap

The translation bound and the sequence of slopes are fixed across
all grids. Bodies and samples can be chosen independently at each
resolution. Arbitrarily fine successful tests already suffice.
-/

namespace OrourkeSofa.Remote.TimedPassage

open Set Filter Topology Schedule TimedCode TimeMesh PoseSamples Limit
def trial (n : ℕ) : ℚ := (Discrete.coefficient n:ℚ)/((n:ℚ)+4)^3

noncomputable section

def enough (M : ℚ) (v : ℝ) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) :=
  ∃ S ∈ rows M R D n, v ≤ count S

variable {M : ℚ} {v : ℝ} {R n : ℕ} {D : ℕ → ℕ}

theorem compare {x : ℚ} : passes M x R D n ↔ enough M x R D n := by
  unfold passes enough
  exact exists_congr fun S => and_congr_right fun _ => by rw [← Rat.cast_le (K:=ℝ),size_eq]

theorem forward (hm : 0 < (M:ℝ)) (h : timed M v R D) (hn : 0 < n) :
    enough M v R D n := by
  obtain ⟨S,A,k,b,p,w⟩ := PoseSamples.encode hn hm h
  exact ⟨S,(rows_iff M D S hn).mpr ⟨A,k,p,w⟩,b⟩

theorem recover (hn : 0 < n) (h : enough M v R D n) :
    (v,9*step n) ∈ Snapshot.records M R D := by
  obtain ⟨S,c,b⟩ := h
  obtain ⟨A,k,p,w⟩ := (rows_iff M D S hn).mp c
  exact TimeMesh.record hn k b (fun a => PoseSamples.in_box hn (A a))
    (fun a => ⟨(A a).1,rfl⟩) p w

theorem limit (hm : 0 < (M:ℝ)) {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 v))
    (h : ∃ᶠ n in atTop, enough M (z n) R D n) : timed M v R D := by
  refine Snapshot.limit hm hz TimeMesh.tends ?_
  exact (h.and_eventually (eventually_gt_atTop 0)).mono fun _ a => recover a.2 a.1

theorem fine (hm : 0 < (M:ℝ)) :
    timed M v R D ↔ ∃ᶠ n in atTop, enough M v R D n :=
  ⟨fun h => ((eventually_gt_atTop 0).mono fun _ hn => forward hm h hn).frequently,
    fun h => limit hm tendsto_const_nhds h⟩

theorem all_levels (hm : 0 < (M:ℝ)) :
    timed M v R D ↔ ∀ n, 0 < n → enough M v R D n :=
  ⟨fun h _ => forward hm h,
    fun h => (fine hm).mpr (((eventually_gt_atTop 0).mono h).frequently)⟩

theorem passage (hm : 0 < (M:ℝ)) :
    (∃ w ∈ physicalVolumes M, v ≤ w) ↔ ∃ R D, ∀ n, 0 < n → enough M v R D n := by
  rw [Schedule.criterion hm]
  exact exists_congr fun _ => exists_congr fun _ => all_levels hm

theorem rational (hm : 0 < (M:ℝ)) (x : ℚ) :
    (∃ w ∈ physicalVolumes M, (x:ℝ) ≤ w) ↔ ∃ R D, ∀ n, 0 < n → passes M x R D n := by
  simp only [passage hm,compare]

theorem criterion (hm : 0 < (M:ℝ)) {z : ℕ → ℚ} (hz : Tendsto (fun n => (z n:ℝ)) atTop (𝓝 v))
    (h : ∀ n, 0 < n → (z n:ℝ) ≤ v) :
    (∃ w ∈ physicalVolumes M, v ≤ w) ↔ ∃ R D, ∀ n, 0 < n → passes M (z n) R D n := by
  constructor
  · intro a
    obtain ⟨R,D,k⟩ := (passage hm).mp a
    refine ⟨R,D,fun n hn => compare.mpr ?_⟩
    obtain ⟨S,c,b⟩ := k n hn
    exact ⟨S,c,(h n hn).trans b⟩
  · rintro ⟨R,D,k⟩
    apply Schedule.passage (D:=D) (R:=R)
    exact limit hm hz (((eventually_gt_atTop 0).mono fun n hn => compare.mp (k n hn)).frequently)

theorem ordinary_max (hm : 0 < (M:ℝ)) :
    Margins.valueAt M ∈ physicalVolumes M ↔
      ∃ R D, ∀ n, 0 < n → enough M (Margins.valueAt M) R D n := by
  rw [← passage hm]
  refine ⟨fun h => ⟨_,h,le_rfl⟩,?_⟩
  rintro ⟨w,h,b⟩
  rwa [le_antisymm b (le_csSup (Transfer.bounded hm) h)]

theorem strict_value (hm : 0 < (M:ℝ)) (q : ℚ) :
    (q:ℝ) < Margins.valueAt M ↔
      ∃ r : ℚ, q < r ∧ ∃ R D, ∀ n, 0 < n → passes M r R D n := by
  simp only [← rational hm]
  constructor
  · intro h
    obtain ⟨w,hw,l⟩ := exists_lt_of_lt_csSup (RightLimit.nonempty hm) h
    obtain ⟨r,t,u⟩ := exists_rat_btwn l
    exact ⟨r,by exact_mod_cast t,w,hw,u.le⟩
  · rintro ⟨r,t,w,hw,l⟩
    exact (show (q:ℝ) < r by exact_mod_cast t).trans_le (l.trans (le_csSup (Transfer.bounded hm) hw))

theorem relaxed_max (hm : 0 < (M:ℝ)) :
    LeftLimit.relaxedAt M ∈ physicalVolumes M ↔
      ∃ R D, ∀ k : ℕ, ∀ᶠ n in atTop,
        passes M (GapCount.estimate M n-1/((k:ℚ)+1)) R D n := by
  constructor
  · intro h
    obtain ⟨R,D,k⟩ := (passage hm).mp ⟨_,h,le_rfl⟩
    refine ⟨R,D,fun j => ?_⟩
    have e : LeftLimit.relaxedAt M < LeftLimit.relaxedAt M+1/((j:ℝ)+1) :=
      lt_add_of_pos_right _ (by positivity)
    filter_upwards [eventually_gt_atTop 0,(OneSided.to_maximum hm).eventually (gt_mem_nhds e)]
      with n hn b
    obtain ⟨S,c,a⟩ := k n hn
    refine compare.mpr ⟨S,c,?_⟩
    push_cast
    change (GapCount.estimate M n:ℝ) < _ at b
    linarith
  · rintro ⟨R,D,h⟩
    have hit (k : ℕ) : timed M (LeftLimit.relaxedAt M-1/((k:ℝ)+1)) R D := by
      apply (fine hm).mpr
      apply Filter.Eventually.frequently
      filter_upwards [h k,eventually_gt_atTop 0] with n c hn
      obtain ⟨S,a,b⟩ := compare.mp c
      refine ⟨S,a,le_trans ?_ b⟩
      push_cast
      gcongr
      exact GapCount.upper hn hm
    have all : ∀ n, 0 < n → enough M (LeftLimit.relaxedAt M) R D n := by
      intro n hn
      by_contra miss
      let T := rows M R D n
      obtain ⟨S,c,b⟩ := forward hm (hit 0) hn
      obtain ⟨U,u,l⟩ := Finset.exists_max_image T count ⟨S,c⟩
      have lt : count U < LeftLimit.relaxedAt M :=
        lt_of_not_ge (fun a => miss ⟨U,u,a⟩)
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
      obtain ⟨V,p,k⟩ := forward hm (hit j) hn
      linarith [l V p]
    obtain ⟨w,hw,b⟩ := (passage hm).mpr ⟨R,D,all⟩
    have e := (le_csSup (Transfer.bounded hm) hw).trans (LeftLimit.squeeze hm).2.2
    rwa [le_antisymm b e]

theorem floor (hn : 0 < n) :
    (trial n:ℝ) ≤ Distant.V ∧ Distant.V-72/(n:ℝ) ≤ (trial n:ℝ) := by
  have eq : sSup (physicalVolumes 6) = Distant.V := (Discrete.integer_series le_rfl).2.1
  obtain ⟨a,b,c⟩ := Discrete.integer_enclosure le_rfl hn
  unfold trial
  push_cast
  rw [← eq]
  exact ⟨a,by linarith⟩

theorem distant_limit : Tendsto (fun n => (trial n:ℝ)) atTop (𝓝 Distant.V) := by
  have h : Tendsto (fun n : ℕ => 72/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a : Tendsto (fun n : ℕ => Distant.V-72/(n:ℝ)) atTop (𝓝 Distant.V) := by
    simpa using (tendsto_const_nhds (x:=Distant.V)).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => (floor hn).2
  · exact (eventually_gt_atTop 0).mono fun n hn => (floor hn).1

theorem six :
    Distant.V ∈ physicalVolumes 6 ↔ ∃ R D, ∀ n, 0 < n → passes 6 (trial n) R D n := by
  have h := criterion (M:=6) (by norm_num) distant_limit (fun _ hn => (floor hn).1)
  rw [Rat.cast_ofNat] at h
  rw [← h]
  refine ⟨fun h => ⟨_,h,le_rfl⟩,?_⟩
  rintro ⟨w,hw,b⟩
  rwa [le_antisymm b ((Discrete.integer_lub le_rfl).1 hw)]

#print axioms compare
#print axioms forward
#print axioms recover
#print axioms limit
#print axioms fine
#print axioms all_levels
#print axioms passage
#print axioms rational
#print axioms criterion
#print axioms ordinary_max
#print axioms strict_value
#print axioms relaxed_max
#print axioms floor
#print axioms distant_limit
#print axioms six

end
end OrourkeSofa.Remote.TimedPassage
