import RemoteTimedRefine
import RemoteVolumeSets

/-!
# The maximum volume for a fixed schedule

An empty search has score -1. A score tending to zero is therefore
distinguished from the absence of a passage. The dyadic scores decrease,
giving a series with nonnegative terms for each choice of bounds.
-/

namespace OrourkeSofa.Remote.TimedLimit

open Set Filter Topology Schedule TimedCode TimeMesh TimedPassage

def score (M : ℚ) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) : ℚ :=
  if h : (rows M R D n).Nonempty then (rows M R D n).sup' h size else -1

def loss (M : ℚ) (R : ℕ) (D : ℕ → ℕ) (k : ℕ) :=
  score M R D (2^k) - score M R D (2^(k+1))

noncomputable section

def value (M : ℚ) (R : ℕ) (D : ℕ → ℕ) := ⨅ n : ℕ, (score M R D (n+1):ℝ)

variable {M : ℚ} {v : ℝ} {R n : ℕ} {D : ℕ → ℕ}

theorem attains (h : (rows M R D n).Nonempty) :
    ∃ S ∈ rows M R D n, score M R D n = size S := by
  rw [score,dite_eq_left h]
  exact Finset.exists_mem_eq_sup' h size

theorem higher {S : Finset (Index n)} (h : S ∈ rows M R D n) :
    size S ≤ score M R D n := by
  rw [score,dite_eq_left (show (rows M R D n).Nonempty from ⟨S,h⟩)]
  exact Finset.le_sup' size h

theorem lower (M : ℚ) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) : -1 ≤ score M R D n := by
  by_cases h : (rows M R D n).Nonempty
  · obtain ⟨S,_,e⟩ := attains h
    rw [e]
    exact le_trans (by norm_num : (-1:ℚ) ≤ 0) (by unfold size; positivity)
  rw [score,dite_eq_right h]

theorem halves (hn : 0 < n) : score M R D (2*n) ≤ score M R D n := by
  by_cases h : (rows M R D (2*n)).Nonempty
  · obtain ⟨S,c,e⟩ := attains h
    rw [e]
    exact (TimedRefine.score S).trans (higher (TimedRefine.parent_row hn c))
  rw [score,dite_eq_right h]
  exact lower _ _ _ _

theorem test_iff (hv : 0 ≤ v) :
    enough M v R D n ↔ v ≤ (score M R D n:ℝ) := by
  constructor
  · rintro ⟨S,c,b⟩
    rw [← size_eq] at b
    exact b.trans (by exact_mod_cast higher c)
  · intro h
    by_cases k : (rows M R D n).Nonempty
    · obtain ⟨S,c,e⟩ := attains k
      exact ⟨S,c,by rwa [e,size_eq] at h⟩
    rw [score,dite_eq_right k] at h
    norm_num at h
    linarith

theorem bound (hn : 0 < n) : value M R D ≤ (score M R D n:ℝ) := by
  have b : BddBelow (range fun k : ℕ => (score M R D (k+1):ℝ)) := by
    refine ⟨-1,?_⟩
    rintro _ ⟨k,rfl⟩
    change -1 ≤ (score M R D (k+1):ℝ)
    exact_mod_cast lower M R D (k+1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ciInf_le b k

theorem timed_iff (hm : 0 < (M:ℝ)) (hv : 0 ≤ v) :
    timed M v R D ↔ v ≤ value M R D := by
  rw [all_levels hm]
  exact ⟨fun h => le_ciInf fun k => (test_iff hv).mp (h (k+1) (by omega)),
    fun h _ hn => (test_iff hv).mpr (h.trans (bound hn))⟩

theorem fails (hm : 0 < (M:ℝ)) (h : ¬timed M 0 R D) :
    ∀ᶠ n in atTop, score M R D n = -1 := by
  rw [fine hm,not_frequently] at h
  filter_upwards [h] with n bad
  have e : ¬(rows M R D n).Nonempty := by
    rintro ⟨S,c⟩
    exact bad ⟨S,c,by unfold count; positivity⟩
  rw [score,dite_eq_right e]

theorem infeasible (hm : 0 < (M:ℝ)) (h : ¬timed M 0 R D) :
    value M R D = -1 := by
  obtain ⟨n,a,b⟩ := ((fails hm h).and (eventually_gt_atTop 0)).exists
  refine le_antisymm ((bound b).trans ?_) (le_ciInf fun k => ?_)
  · simp [a]
  · exact_mod_cast lower M R D (k+1)

theorem converges (hm : 0 < (M:ℝ)) (R : ℕ) (D : ℕ → ℕ) :
    Tendsto (fun n => (score M R D n:ℝ)) atTop (𝓝 (value M R D)) := by
  by_cases h : timed M 0 R D
  · refine tendsto_order.mpr ⟨fun a ha => (eventually_gt_atTop 0).mono
      (fun n hn => ha.trans_le (bound hn)),?_⟩
    intro b hb
    have p := ((timed_iff hm le_rfl).mp h).trans hb.le
    by_contra bad
    have t := (fine hm).mpr ((not_eventually.mp bad).mono fun _ e =>
      (test_iff p).mpr (le_of_not_gt e))
    exact hb.not_ge ((timed_iff hm p).mp t)
  rw [infeasible hm h]
  exact tendsto_const_nhds.congr' ((fails hm h).mono fun n e => by simp [e])

theorem series (hm : 0 < (M:ℝ)) (R : ℕ) (D : ℕ → ℕ) :
    HasSum (fun k => (loss M R D k:ℝ)) ((score M R D 1:ℝ)-value M R D) := by
  have t : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have p (k : ℕ) : 0 ≤ (loss M R D k:ℝ) := by
    unfold loss
    rw [pow_succ',Rat.cast_sub]
    apply sub_nonneg.mpr
    exact_mod_cast halves (M:=M) (R:=R) (D:=D) (by positivity : 0 < (2:ℕ)^k)
  refine (hasSum_iff_tendsto_nat_of_nonneg p _).mpr ?_
  have s (n : ℕ) : ∑ k ∈ Finset.range n, (loss M R D k:ℝ) =
      (score M R D 1:ℝ)-score M R D (2^n) := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih,loss,Rat.cast_sub]; ring
  simp_rw [s]
  exact tendsto_const_nhds.sub ((converges hm R D).comp t)

/-- The interval is empty precisely for the sentinel value -1. -/
theorem interval (hm : 0 < (M:ℝ)) (R : ℕ) (D : ℕ → ℕ) :
    {v | 0 ≤ v ∧ timed M v R D} = Icc 0 (value M R D) := by
  ext v
  exact and_congr_right fun h => timed_iff hm h

theorem ordinary (hm : 0 < (M:ℝ)) (hv : 0 ≤ v) :
    v ∈ physicalVolumes M ↔ ∃ R D, v ≤ value M R D := by
  simp only [← timed_iff hm hv,← Schedule.criterion hm,VolumeSets.enough hm hv]

theorem attained (hm : 0 < (M:ℝ)) :
    Margins.valueAt M ∈ physicalVolumes M ↔ ∃ R D, value M R D = Margins.valueAt M := by
  have p := (RightLimit.positive hm).le
  rw [ordinary hm p]
  refine ⟨?_,by rintro ⟨R,D,e⟩; exact ⟨R,D,e.ge⟩⟩
  rintro ⟨R,D,h⟩
  have a := (ordinary hm (p.trans h)).mpr ⟨R,D,le_rfl⟩
  exact ⟨R,D,le_antisymm (le_csSup (Transfer.bounded hm) a) h⟩

#print axioms attains
#print axioms higher
#print axioms lower
#print axioms halves
#print axioms test_iff
#print axioms bound
#print axioms timed_iff
#print axioms fails
#print axioms infeasible
#print axioms converges
#print axioms series
#print axioms interval
#print axioms ordinary
#print axioms attained

end
end OrourkeSofa.Remote.TimedLimit
