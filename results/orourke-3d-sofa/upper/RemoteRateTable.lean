import RemoteOneSided
import RemoteInverse

/-!
# A rational table on a bounded gap coordinate

Use x = M/(M+1). One row of n+1 tests controls the three graphs for
all real lengths and their common inverse for all target volumes.
The sum of vertical errors stays bounded as the mesh tends to zero.
-/

namespace OrourkeSofa.Remote.RateTable

open Set Limit Clearance Distant LeftLimit RightLimit Frontier OneSided

def node (n j : ℕ) : ℚ := (j:ℚ) / ((n:ℚ)-j)
def entry (n j : ℕ) : ℚ :=
  if j = 0 then 9 else if j < n then min 9 (OneSided.score (node n j) n) else 0

noncomputable section

def coord (M : ℝ) := M/(M+1)

variable {n i j : ℕ} {M L : ℝ}

theorem universal (hm : 0 < M) : relaxedAt M ≤ 9 := by
  obtain ⟨B,c,b,⟨g,t,en,ex,k⟩,e⟩ := (LeftLimit.maximum hm).1.1
  let E := rotated g.1 B
  have hc : IsCompact E := c.image (rot_continuous g.1)
  have hb : IsConnected E := b.image _ (rot_continuous g.1).continuousOn
  have f : UniversalBox.fixed M E := UniversalBox.turn en ex k
  let top : P := fun i => if i = 0 then 9 else 1
  have p : (0:P) ≤ top := by intro i; change (0:ℝ) ≤ _; unfold top; split <;> norm_num
  have box : recenter E (supportMin E) ⊆ Icc 0 top := by
    rintro _ ⟨x,hx,rfl⟩
    constructor
    · intro i
      have lo := (bounds hc hx north i).1
      rw [north_rot] at lo
      exact sub_nonneg.mpr lo
    · intro i
      obtain ⟨u,hu⟩ := attained_min hc hb.nonempty north i
      rw [north_rot] at hu
      change x i-minimum E north i ≤ _
      rw [← hu]
      exact UniversalBox.span hm hb f hx u.property i
  have v : vol (Icc 0 top) = 9 := by
    rw [vol,Real.volume_Icc_pi_toReal p]
    norm_num [top,Fin.prod_univ_succ]
  have h := Grow.mono box isCompact_Icc
  rw [v,recenter_vol,show vol E = vol B from rotated_volume k.left.1 c,e] at h
  exact h

theorem cap (hm : 0 < M) : leftRate M ≤ 9 := by
  rw [leftRate,div_le_iff₀ (by positivity)]
  exact (universal hm).trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by linarith)))

theorem pos (hm : 0 < M) : 0 < rightRate M := by
  have h := (LeftLimit.squeeze hm).1
  rw [openAt,open_sup hm] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem range (hm : 0 < M) : 0 < coord M ∧ coord M < 1 :=
  ⟨div_pos hm (by linarith),(div_lt_one (by linarith : 0 < M+1)).mpr (by linarith)⟩

theorem order (hm : 0 ≤ M) (hl : 0 ≤ L) : coord M ≤ coord L ↔ M ≤ L := by
  rw [coord,coord,div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro <;> linarith

theorem node_pos (hj : 0 < j) (lt : j < n) : 0 < (node n j : ℝ) := by
  have h : (j:ℝ) < n := by exact_mod_cast lt
  unfold node
  push_cast
  exact div_pos (by positivity) (by linarith)

theorem node_eq (lt : j < n) : coord (node n j) = (j:ℝ)/n := by
  have h : (j:ℝ) < n := by exact_mod_cast lt
  have p : 0 < (n:ℝ)-j := by linarith
  have a : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  unfold node coord
  push_cast
  rw [div_add_one p.ne',add_sub_cancel,div_div_div_cancel_right₀ p.ne']

theorem in_range (n j : ℕ) : (0:ℝ) ≤ entry n j ∧ (entry n j:ℝ) ≤ 9 := by
  by_cases h : j = 0
  · norm_num [entry,h]
  by_cases lt : j < n
  · have p := node_pos (Nat.pos_of_ne_zero h) lt
    have a := between p
    have b := OneSided.high (Nat.zero_lt_of_lt lt) p
    rw [entry,ite_eq_right h,ite_eq_left lt,Rat.cast_min]
    push_cast
    exact ⟨le_min (by norm_num) (((pos p).le.trans a.1).trans (a.2.trans b)),min_le_left _ _⟩
  · norm_num [entry,h,lt]

theorem top (hm : 0 < M) (hi : i < n) (h : (i:ℝ)/n ≤ coord M) :
    leftRate M ≤ (entry n i:ℝ) := by
  have hn := Nat.zero_lt_of_lt hi
  rcases Nat.eq_zero_or_pos i with z|z
  · simpa [entry,z] using cap hm
  have p := node_pos z hi
  have k := (order p.le hm.le).mp ((node_eq hi).trans_le h)
  have a : leftRate M ≤ leftRate (node n i) := by
    rcases k.eq_or_lt with e|e
    · rw [e]
    · exact (later p e).trans (between p).2
  rw [entry,ite_eq_right z.ne',ite_eq_left hi,Rat.cast_min]
  push_cast
  exact le_min (cap hm) (a.trans (OneSided.high hn p))

/-- A full grid step of slack makes the comparison strict, also at
a mesh point. -/
theorem shifted (hn : 0 < n) (hj : j < n) (hm : 0 < M)
    (h : coord M ≤ ((j:ℝ)-16)/n) : M < Padded.gap (node n j) n := by
  have a : 0 < (n:ℝ) := by exact_mod_cast hn
  have b : (j:ℝ) < n := by exact_mod_cast hj
  have p : 0 < (n:ℝ)-j := by linarith
  have q : 0 < (M+1) := by linarith
  have z : 0 < (j:ℝ) := by
    have e := (range hm).1.trans_le h
    linarith only [(lt_div_iff₀ a).mp e]
  have t := (div_le_div_iff₀ q a).mp h
  rw [Padded.gap,lt_sub_iff_add_lt,lt_div_iff₀ (zero_lt_one.trans (Padded.cost hn).2),
    (Padded.cost hn).1,node]
  push_cast
  rw [div_add_one p.ne',add_sub_cancel]
  apply (lt_div_iff₀ p).mpr
  field_simp
  linarith only [mul_le_mul_of_nonneg_right t a.le,mul_pos z q]

theorem bottom (hm : 0 < M) (hn : 0 < n) (h : coord M ≤ ((i:ℝ)+1)/n) :
    (entry n (i+17):ℝ) < rightRate M := by
  rw [entry,ite_eq_right (by omega : i+17 ≠ 0)]
  split
  next lt =>
    have p := node_pos (by omega : 0 < i+17) lt
    have d := shifted hn lt hm (by push_cast; convert h using 1; ring)
    rw [Rat.cast_min]
    exact ((min_le_right _ _).trans (OneSided.low hn p (hm.trans d))).trans_lt (rate_below hm d)
  next => simpa using pos hm

theorem brackets (hm : 0 < M) (hi : i < n) (h : coord M ∈ Icc ((i:ℝ)/n) (((i:ℝ)+1)/n)) :
    (entry n (i+17):ℝ) < rightRate M ∧ rightRate M ≤ rate M ∧
    rate M ≤ leftRate M ∧ leftRate M ≤ (entry n i:ℝ) :=
  ⟨bottom hm (Nat.zero_lt_of_lt hi) h.2,(between hm).1,(between hm).2,top hm hi h.1⟩

theorem telescope (n : ℕ) :
    ∑ i ∈ Finset.range n, ((entry n i:ℝ)-entry n (i+17)) ≤ 153 := by
  by_cases hn : n = 0
  · simp [hn]
  let f : ℕ → ℝ := fun i => entry n i
  have e := Finset.sum_range_add f 17 n
  rw [add_comm 17 n,Finset.sum_range_add f n 17] at e
  have z : ∑ i ∈ Finset.range 17, f (n+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [f,entry,hn]
  have a : ∑ i ∈ Finset.range 17, f i ≤ 153 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 17, (9:ℝ) := Finset.sum_le_sum (fun i _ => (in_range n i).2)
      _ = _ := by norm_num
  rw [Finset.sum_sub_distrib]
  rw [z] at e
  simp only [f,add_comm 17 _] at e
  unfold f at a
  linarith

#print axioms universal
#print axioms cap
#print axioms pos
#print axioms range
#print axioms order
#print axioms node_pos
#print axioms node_eq
#print axioms in_range
#print axioms top
#print axioms shifted
#print axioms bottom
#print axioms brackets
#print axioms telescope

end
end OrourkeSofa.Remote.RateTable
