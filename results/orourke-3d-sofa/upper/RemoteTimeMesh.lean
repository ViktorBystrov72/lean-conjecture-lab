import RemoteSnapshot

/-!
# From finite samples to witnesses for the closed limit test

Use the nearest time on the left. No adjacency condition on successive
rotation cells is needed. The slack accounts for two changes of sample
time, the rounding of the pose and the covering of whole material cubes.
-/

namespace OrourkeSofa.Remote.TimeMesh

open Set Matrix TopologicalSpace Limit Schedule Padded Snapshot CompactFamily Filter Topology
noncomputable section

abbrev Tick (n : ℕ) := Fin (n+1)
variable {n R : ℕ} {D : ℕ → ℕ} {M v : ℝ}

def node (hn : 0 < n) (a : Tick n) : Time :=
  ⟨(a.val:ℝ)/n,div_nonneg (by positivity) (by positivity),
    (div_le_one (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
      (by exact_mod_cast Nat.le_of_lt_succ a.isLt)⟩

def sample (n : ℕ) (s : Time) : Tick n :=
  ⟨⌊(s:ℝ)*n⌋₊,Nat.lt_succ_of_le (by
    have h := (Nat.floor_le (mul_nonneg s.property.1 (Nat.cast_nonneg (α:=ℝ) n))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) s.property.2)
    exact_mod_cast h)⟩

theorem at_zero (n : ℕ) : sample n 0 = 0 := by apply Fin.ext; simp [sample]
theorem at_one (n : ℕ) : sample n 1 = Fin.last n := by apply Fin.ext; simp [sample]

theorem first (hn : 0 < n) : node hn 0 = 0 := by apply Subtype.ext; simp [node]

theorem last (hn : 0 < n) : node hn (Fin.last n) = 1 := by
  apply Subtype.ext
  simp [node,hn.ne']

theorem near (hn : 0 < n) (s : Time) : dist (node hn (sample n s)) s ≤ step n := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := Nat.floor_le (mul_nonneg s.property.1 pos.le)
  have b := Nat.lt_floor_add_one ((s:ℝ)*n)
  change dist ((⌊(s:ℝ)*n⌋₊:ℝ)/n) (s:ℝ) ≤ 1/(n:ℝ)
  rw [Real.dist_eq,abs_le]
  generalize h : (⌊(s:ℝ)*n⌋₊:ℝ) = k at *
  constructor <;> field_simp <;> linarith

theorem sampled (hn : 0 < n) (s t : Time) :
    dist (node hn (sample n s)) (node hn (sample n t)) ≤ dist s t+9*step n := by
  let a := node hn (sample n s)
  let b := node hn (sample n t)
  have x : dist a s ≤ step n := near hn s
  have y : dist t b ≤ step n := (dist_comm t b).trans_le (near hn t)
  change dist a b ≤ _
  linarith [dist_triangle a s b,dist_triangle s t b,step_nonneg n]

def pace (hn : 0 < n) (D : ℕ → ℕ) (F : Tick n → MatrixPose) :=
  ∀ (j : Fin n) (a b : Tick n) (i : Axis),
    |coord (F a) i-coord (F b) i| ≤ test D j.val (node hn a) (node hn b) 0+4*step n

def place (g : MatrixPose) (i : Index n) := applyPose g ((2:ℝ) • siteAt i)

def sites (M e : ℝ) (S : Finset (Index n)) (F : Tick n → MatrixPose) :=
  (∀ i : S, Snapshot.entry e (place (F 0) i.val)) ∧
  (∀ i : S, Padded.finish M e (place (F (Fin.last n)) i.val)) ∧
  ∀ a, ∀ i : S, room M e (place (F a) i.val)

def count (S : Finset (Index n)) := 8*((S.card:ℝ)/(n:ℝ)^3)

theorem paced (hn : 0 < n) {F : Tick n → MatrixPose} (h : pace hn D F) :
    follows D (9*step n) (fun s => F (sample n s)) := by
  intro j s t i
  rcases lt_or_ge j n with e|e
  · right
    refine (h ⟨j,e⟩ _ _ i).trans ?_
    simp only [test,add_zero]
    linarith only [step_nonneg n,
      mul_le_mul_of_nonneg_left (sampled hn s t) (Nat.cast_nonneg (α:=ℝ) (D j))]
  · left
    have a : (n:ℝ) ≤ j := by exact_mod_cast e
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold step
    field_simp
    linarith

theorem start_near {x y : P} {e d : ℝ} (h : Near x y d) (a : Snapshot.entry e x) :
    Snapshot.entry (e+d) y :=
  ⟨by linarith [(abs_le.mp (h 0)).1,a.1],(perturb h 0 e).2.1 a.2⟩

theorem cover (hn : 0 < n) {g : MatrixPose} (hg : ∃ j : Facet n, g.1 = matrixOf (facetCenter j))
    {i : Index n} {p : P} (hp : p ∈ cubeAt n i) :
    Near (place g i) (applyPose g ((2:ℝ) • p)) (Padded.error n) := by
  obtain ⟨j,hj⟩ := hg
  rcases g with ⟨A,t⟩
  change A = _ at hj
  subst A
  exact (rounding (material hn) (orientations hn) (i:=i) (p:=p) hp
    (cell_center (orientations hn) j) t).symm

theorem record (hn : 0 < n) {F : Tick n → MatrixPose} {S : Finset (Index n)}
    (hs : Discrete.connected S) (hv : v ≤ count S) (hf : ∀ a, F a ∈ boxOf R)
    (hc : ∀ a, ∃ j : Facet n, (F a).1 = matrixOf (facetCenter j))
    (h : pace hn D F) (p : sites M (5*step n) S F) :
    (v,9*step n) ∈ Snapshot.records M R D := by
  have link := (Discrete.linked_iff hn S).mp hs
  let A := (S : Set (Index n))
  let B := (material hn).raw A
  have c : IsConnected B := ((material hn).raw_path link).isConnected
  have a : v/8 ≤ vol B := by
    rw [show vol B = _ from cover_vol hn A,show A.ncard = S.card from ncard_coe_finset S]
    unfold count at hv
    linarith
  refine ⟨⟨B,(material hn).raw_compact A⟩,(material hn).raw_inside A,
    fun s => F (sample n s),fun s => hf _,c,a,paced hn h,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ B from hx)
    simp only [at_zero]
    rw [show 9*step n = 5*step n+Padded.error n by unfold Padded.error; ring]
    exact start_near (cover hn (hc 0) (i:=i.val) hi) (p.1 ⟨i.val,i.property⟩)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ B from hx)
    simp only [at_one]
    rw [show 9*step n = 5*step n+Padded.error n by unfold Padded.error; ring]
    exact (perturb (cover hn (hc (Fin.last n)) (i:=i.val) hi) M (5*step n)).2.2 (p.2.1 ⟨i.val,i.property⟩)
  · intro s x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ B from hx)
    rw [show 9*step n = 5*step n+Padded.error n by unfold Padded.error; ring]
    exact (perturb (cover hn (hc (sample n s)) (i:=i.val) hi) M (5*step n)).1 (p.2.2 _ ⟨i.val,i.property⟩)

theorem tends : Tendsto (fun n : ℕ => 9*step n) atTop (𝓝 0) := by
  have h : Tendsto step atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using h.const_mul 9

#print axioms at_zero
#print axioms at_one
#print axioms first
#print axioms last
#print axioms near
#print axioms sampled
#print axioms paced
#print axioms start_near
#print axioms cover
#print axioms record
#print axioms tends

end
end OrourkeSofa.Remote.TimeMesh
