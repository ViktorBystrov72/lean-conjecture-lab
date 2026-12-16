import RemoteGrow
import RemoteClosedTransfer

/-!
# A single critical gap for each positive normalized volume

Dividing volume by (M+1)^3 puts the three passage problems in the
same strictly ordered family. The boundary pairs of all three planar
feasibility sets coincide, even if an entire vertical segment occurs.
-/

namespace OrourkeSofa.Remote.Frontier

open Set Filter Topology Limit Clearance Distant Transfer Margins RightLimit LeftLimit
noncomputable section

variable {M L r : ℝ}

def leftRate (M : ℝ) := relaxedAt M / (M+1)^3

theorem left_limit (hm : 0 < M) : Tendsto rate (𝓝[<] M) (𝓝 (leftRate M)) := by
  have c : Continuous (fun x : ℝ => (x+1)^3) := by fun_prop
  exact (LeftLimit.maximum hm).2.div (c.continuousWithinAt (x:=M) (s:=Iio M)).tendsto (by positivity)

theorem between (hm : 0 < M) : rightRate M ≤ rate M ∧ rate M ≤ leftRate M :=
  ⟨rate_above hm,div_le_div_of_nonneg_right (squeeze hm).2.2 (by positivity)⟩

theorem later (hm : 0 < M) (lt : M < L) : leftRate L ≤ rate M := by
  apply le_of_tendsto (left_limit (hm.trans lt))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lt)] with x hx
  exact (strict_rate hm (hm.trans hx) hx).le

theorem ordered (hm : 0 < M) (lt : M < L) : leftRate L < rightRate M := by
  obtain ⟨x,i,j⟩ := exists_between lt
  exact (later (hm.trans i) j).trans_lt (rate_below hm i)

theorem before (hm : 0 < M) (h : leftRate M < r) :
    ∃ x, 0 < x ∧ x < M ∧ rate x < r := by
  have a : ∀ᶠ x in 𝓝[<] M, 0 < x ∧ x < M ∧ rate x < r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm),self_mem_nhdsWithin,
      (left_limit hm).eventually (gt_mem_nhds h)] with x hx e k
    exact ⟨hx,e,k⟩
  exact a.exists

theorem after (h : r < rightRate M) :
    ∃ x, M < x ∧ r < rate x := by
  obtain ⟨_,⟨x,hx,rfl⟩,lt⟩ := exists_lt_of_lt_csSup
    (show (rate '' Ioi M).Nonempty from nonempty_Ioi.image rate) h
  exact ⟨x,hx,lt⟩

def levels (r : ℝ) := insert (0 : ℝ) {x | 0 < x ∧ r < rate x}
def critical (r : ℝ) := sSup (levels r)

theorem finite (hr : 0 < r) : BddAbove (levels r) := by
  let U := max 6 (V/r)
  have a : 6 ≤ U := le_max_left _ _
  have b : V/r ≤ U := le_max_right _ _
  have c : V ≤ U*r := (div_le_iff₀ hr).mp b
  have val : valueAt U = V :=
    (ClosedTransfer.series ((gap_length (le_refl (6 : ℝ))).le.trans a)).csSup_eq
      (RightLimit.nonempty (by linarith))
  have pow : U ≤ (U+1)^3 := by
    nlinarith [pow_nonneg (show 0 ≤ U by linarith) 3,sq_nonneg U]
  have hi : rate U ≤ r := by
    rw [rate,val,div_le_iff₀ (by linarith [pow_pos (show 0 < U+1 by linarith) 3]),mul_comm]
    exact c.trans (mul_le_mul_of_nonneg_right pow hr.le)
  refine ⟨U,?_⟩
  rintro x (rfl|⟨hx,lt⟩)
  · linarith
  · exact le_of_not_gt fun e => lt.not_ge
      ((strict_rate (show 0 < U by linarith) hx e).le.trans hi)

theorem nonneg (hr : 0 < r) : 0 ≤ critical r :=
  le_csSup (finite hr) (mem_insert _ _)

theorem open_type (hr : 0 < r) (hm : 0 < M) : M < critical r ↔ r < rightRate M := by
  constructor
  · intro h
    obtain ⟨x,hx,m⟩ := exists_lt_of_lt_csSup (show (levels r).Nonempty from ⟨0,mem_insert _ _⟩) h
    rcases hx with rfl|⟨_,e⟩
    · linarith
    · exact e.trans (rate_below hm m)
  · intro h
    obtain ⟨x,m,e⟩ := after h
    exact m.trans_le (le_csSup (finite hr) (Or.inr ⟨hm.trans m,e⟩))

theorem closed_type (hr : 0 < r) (hm : 0 < M) : M ≤ critical r ↔ r ≤ leftRate M := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨x,p,m,i⟩ := before hm e
    exact i.not_ge (((open_type hr p).mp (m.trans_le h)).le.trans (rate_above p))
  · intro h
    by_contra! e
    obtain ⟨x,i,m⟩ := exists_between e
    have p := (nonneg hr).trans_lt i
    exact i.asymm ((open_type hr p).mpr (h.trans_lt (ordered p m)))

theorem exact_volume (hr : 0 < r) (hm : 0 < M) :
    (M+1)^3*r ∈ openVolumes M ↔ M < critical r := by
  have p : 0 < (M+1)^3 := by positivity
  rw [Grow.interval hm,openAt,open_sup hm,mem_Ico,open_type hr hm,mul_lt_mul_iff_right₀ p]
  exact and_iff_right (mul_pos p hr).le

theorem at_least (hr : 0 < r) (hm : 0 < M) :
    (∃ v ∈ relaxedVolumes M, (M+1)^3*r ≤ v) ↔ M ≤ critical r := by
  have p : 0 < (M+1)^3 := by positivity
  rw [closed_type hr hm,leftRate,le_div_iff₀ p,mul_comm r]
  constructor
  · rintro ⟨v,hv,e⟩
    exact e.trans ((LeftLimit.maximum hm).1.2 hv)
  · exact fun h => ⟨_,(LeftLimit.maximum hm).1.1,h⟩

theorem antitone : AntitoneOn critical (Ioi 0) := by
  intro r hr t _ le
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  rintro x (rfl|⟨a,b⟩)
  · exact nonneg hr
  · exact le_csSup (finite hr) (Or.inr ⟨a,le.trans_lt b⟩)

theorem continuous (hr : 0 < r) : ContinuousAt critical r := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    rcases lt_or_ge a 0 with neg|pos
    · filter_upwards [lt_mem_nhds hr] with x hx
      exact neg.trans_le (nonneg hx)
    obtain ⟨b,i,j⟩ := exists_between ha
    have e := (open_type hr (pos.trans_lt i)).mp j
    filter_upwards [lt_mem_nhds hr,gt_mem_nhds e] with x hx h
    exact i.trans ((open_type hx (pos.trans_lt i)).mpr h)
  · intro a ha
    have p := (nonneg hr).trans_lt ha
    have h : leftRate a < r := lt_of_not_ge (fun e => ha.not_ge ((closed_type hr p).mpr e))
    filter_upwards [lt_mem_nhds hr,lt_mem_nhds h] with x hx i
    exact lt_of_not_ge (fun e => i.not_ge ((closed_type hx p).mp e))

theorem open_sub (M : ℝ) : openVolumes M ⊆ physicalVolumes M := by
  rintro v ⟨B,hc,hb,rfl,g,t,en,ex,path,h,_⟩
  exact ⟨B,hc,hb,⟨g,t,en,ex,path,h⟩,rfl⟩

theorem ordinary_sub (M : ℝ) : physicalVolumes M ⊆ relaxedVolumes M := by
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,Compression.relax pass,rfl⟩

def region (A : ℝ → Set ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1+1)^3*p.2 ∈ A p.1}

variable {A : ℝ → Set ℝ}

theorem region_le (hi : ∀ M, A M ⊆ relaxedVolumes M) {p : ℝ × ℝ}
    (h : p ∈ region A) : p.1 ≤ critical p.2 :=
  (at_least h.2.1 h.1).mp ⟨_,hi _ h.2.2,le_rfl⟩

theorem region_lt (lo : ∀ M, openVolumes M ⊆ A M) (hr : 0 < r) (hm : 0 < M)
    (e : M < critical r) : (M,r) ∈ region A :=
  ⟨hm,hr,lo M ((exact_volume hr hm).mpr e)⟩

theorem closure_iff (lo : ∀ M, openVolumes M ⊆ A M) (hi : ∀ M, A M ⊆ relaxedVolumes M)
    (hr : 0 < r) (hm : 0 < M) :
    (M,r) ∈ closure (region A) ↔ M ≤ critical r := by
  constructor
  · intro h
    by_contra! e
    have f : ContinuousAt (fun p : ℝ × ℝ => critical p.2) (M,r) :=
      (continuous hr).comp_of_eq continuousAt_snd rfl
    have k : ∀ᶠ p : ℝ × ℝ in 𝓝 (M,r), critical p.2 < p.1 :=
      f.eventually_lt continuousAt_fst e
    obtain ⟨p,hp,lt⟩ := ((mem_closure_iff_frequently.mp h).and_eventually k).exists
    exact lt.not_ge (region_le hi hp)
  · intro h
    have t : Tendsto (fun x => (x,r)) (𝓝[<] M) (𝓝 (M,r)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    apply mem_closure_of_tendsto t
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)] with x hx p
    exact region_lt lo hr p (lt_of_lt_of_le hx h)

theorem interior_iff (lo : ∀ M, openVolumes M ⊆ A M) (hi : ∀ M, A M ⊆ relaxedVolumes M)
    (hr : 0 < r) (hm : 0 < M) :
    (M,r) ∈ interior (region A) ↔ M < critical r := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    have t : Tendsto (fun x => (x,r)) (𝓝[>] M) (𝓝 (M,r)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    obtain ⟨x,hx,m⟩ := ((t.eventually h).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact lt_of_lt_of_le m (region_le hi hx)
  · intro h
    have f : ContinuousAt (fun p : ℝ × ℝ => critical p.2) (M,r) :=
      (continuous hr).comp_of_eq continuousAt_snd rfl
    have k : ∀ᶠ p : ℝ × ℝ in 𝓝 (M,r), p.1 < critical p.2 :=
      continuousAt_fst.eventually_lt f h
    filter_upwards [k,continuousAt_fst.eventually (lt_mem_nhds hm),
      continuousAt_snd.eventually (lt_mem_nhds hr)] with p e i j
    exact region_lt lo j i e

theorem boundary (lo : ∀ M, openVolumes M ⊆ A M) (hi : ∀ M, A M ⊆ relaxedVolumes M)
    (hr : 0 < r) (hm : 0 < M) :
    (M,r) ∈ frontier (region A) ↔ M = critical r := by
  rw [frontier,Set.mem_sdiff,closure_iff lo hi hr hm,interior_iff lo hi hr hm,not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

#print axioms left_limit
#print axioms between
#print axioms later
#print axioms ordered
#print axioms before
#print axioms after
#print axioms finite
#print axioms nonneg
#print axioms open_type
#print axioms closed_type
#print axioms exact_volume
#print axioms at_least
#print axioms antitone
#print axioms continuous
#print axioms open_sub
#print axioms ordinary_sub
#print axioms region_le
#print axioms region_lt
#print axioms closure_iff
#print axioms interior_iff
#print axioms boundary

end
end OrourkeSofa.Remote.Frontier
