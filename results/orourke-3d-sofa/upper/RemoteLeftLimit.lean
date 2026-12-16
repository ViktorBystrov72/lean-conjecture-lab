import RemoteClamp
import RemoteRelaxScale

/-!
# The maximum for connected traces at every positive clear length

A bounded set of records contains the graph of the ordinary value.
Closedness gives a relaxed body of at least the left limit volume.
Conversely, rescaling any relaxed passage gives ordinary witnesses
at every smaller positive length, with a factor tending to one.
-/

namespace OrourkeSofa.Remote.LeftLimit

open Set Filter Topology Limit Clearance Transfer Margins RightLimit CompactFamily
noncomputable section

variable {M L U v : ℝ}

def relaxedAt (M : ℝ) := sSup (relaxedVolumes M)
def openAt (M : ℝ) := sSup (openVolumes M)

theorem left_exists (hm : 0 < M) : ∃ w : ℝ, Tendsto valueAt (𝓝[<] M) (𝓝 w) := by
  let f := fun x => rate (max (M/2) x)
  have pos (x : ℝ) : 0 < max (M/2) x := lt_max_of_lt_left (by linarith)
  have anti : AntitoneOn f (Iio M) :=
    fun x _ y _ h => strict_rate.antitoneOn (pos x) (pos y) (max_le_max le_rfl h)
  have low : BddBelow (f '' Iio M) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,rfl⟩
    have a := pos x
    have b := positive a
    unfold f rate
    positivity
  have t := anti.tendsto_nhdsLT low
  have c : Continuous (fun x : ℝ => (x+1)^3) := by fun_prop
  refine ⟨_,((c.continuousWithinAt (x:=M) (s:=Iio M)).tendsto.mul t).congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show M/2 < M by linarith))] with x hx
  change (x+1)^3*rate (max (M/2) x) = valueAt x
  rw [max_eq_right (le_of_lt hx),value_rate (by linarith : 0 < x)]

theorem sup_record (hm : 0 < M) (hl : M ≤ U) :
    (M,valueAt M) ∈ records (U+9+1) := by
  have c : IsClosed {v : ℝ | (M,v) ∈ records (U+9+1)} :=
    (records_closed _).preimage (continuous_const.prodMk continuous_id)
  have sub : physicalVolumes M ⊆ {v : ℝ | (M,v) ∈ records (U+9+1)} :=
    fun _ h => Clamp.record hm hl h
  have result := closure_minimal sub c (csSup_mem_closure (RightLimit.nonempty hm) (bounded hm))
  exact result

theorem from_left (hm : 0 < M) (t : Tendsto valueAt (𝓝[<] M) (𝓝 v)) :
    ∃ w ∈ relaxedVolumes M, v ≤ w := by
  have a : Tendsto (fun x => (x,valueAt x)) (𝓝[<] M) (𝓝 (M,v)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds t
  apply read_record (D:=M+9+1)
  apply (records_closed _).mem_of_tendsto a
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)] with x hx hx'
  exact sup_record hx' (le_of_lt hx)

theorem to_left (hm : 0 < M) (t : Tendsto valueAt (𝓝[<] M) (𝓝 v)) :
    v ∈ upperBounds (relaxedVolumes M) := by
  intro w hw
  have c : Continuous (fun x : ℝ => ((x+1)/(M+1))^3*w) := by fun_prop
  have l : Tendsto (fun x : ℝ => ((x+1)/(M+1))^3*w) (𝓝[<] M) (𝓝 w) := by
    simpa only [div_self (by linarith : M+1 ≠ 0),one_pow,one_mul] using
      (c.continuousWithinAt (x:=M) (s:=Iio M)).tendsto
  apply le_of_tendsto_of_tendsto l t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)] with x hx hx'
  exact le_csSup (bounded hx') (RelaxScale.volume hx' hx hw)

theorem maximum (hm : 0 < M) :
    IsGreatest (relaxedVolumes M) (relaxedAt M) ∧
    Tendsto valueAt (𝓝[<] M) (𝓝 (relaxedAt M)) := by
  obtain ⟨w,t⟩ := left_exists hm
  obtain ⟨v,hv,le⟩ := from_left hm t
  have upper := to_left hm t
  have eq := le_antisymm (upper hv) le
  have top : IsGreatest (relaxedVolumes M) w := ⟨eq ▸ hv,upper⟩
  rw [relaxedAt,top.csSup_eq]
  exact ⟨top,t⟩

theorem squeeze (hm : 0 < M) :
    0 < openAt M ∧ openAt M ≤ valueAt M ∧ valueAt M ≤ relaxedAt M := by
  have h := rate_below hm (show M < M+1 by linarith)
  have p : 0 < rate (M+1) := div_pos (positive (by linarith)) (by positivity)
  refine ⟨?_,?_,?_⟩
  · rw [openAt,open_sup hm]
    exact mul_pos (by positivity) (p.trans h)
  · rw [openAt,open_sup hm]
    exact (mul_le_mul_of_nonneg_left (rate_above hm) (by positivity : 0 ≤ (M+1)^3)).trans_eq
      (value_rate hm)
  · apply csSup_le (RightLimit.nonempty hm)
    rintro v ⟨B,hc,hb,h,rfl⟩
    exact (maximum hm).1.2 ⟨B,hc,hb,Compression.relax h,rfl⟩

/-- Everywhere except at countably many gaps the three suprema agree. -/
theorem exceptions :
    Set.Countable {M : ℝ | 0 < M ∧ openAt M ≠ relaxedAt M} := by
  refine strict_rate.antitoneOn.countable_not_continuousWithinAt.mono ?_
  rintro M ⟨hm,ne⟩
  refine ⟨hm,fun c => ne ?_⟩
  have f : Continuous (fun x : ℝ => (x+1)^3) := by fun_prop
  have cont : ContinuousWithinAt valueAt (Ioi 0) M := by
    refine (f.continuousWithinAt.mul c).congr ?_ (value_rate hm).symm
    exact fun x hx => (value_rate hx).symm
  have pos : Ioi (0:ℝ) ∈ 𝓝 M := Ioi_mem_nhds hm
  have all := cont.continuousAt pos
  exact (tendsto_nhds_unique (right_limit hm) (all.mono_left nhdsWithin_le_nhds)).trans
    (tendsto_nhds_unique (all.mono_left nhdsWithin_le_nhds) (maximum hm).2)

#print axioms left_exists
#print axioms sup_record
#print axioms from_left
#print axioms to_left
#print axioms maximum
#print axioms squeeze
#print axioms exceptions

end
end OrourkeSofa.Remote.LeftLimit
