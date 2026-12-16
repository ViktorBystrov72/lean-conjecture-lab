import RemoteTimeMesh

/-!
# Encoding a physical passage by a rational pose at each sample time

A sample uses a quaternion facet center and an integral translation
in units of 1/n. We never need coherent quaternion signs in time.
-/

namespace OrourkeSofa.Remote.PoseSamples

open Set Matrix TopologicalSpace Limit Schedule TimeMesh CompactFamily Padded

abbrev Shift (n R : ℕ) := Fin 3 → Fin (2*R*n+1)
abbrev Code (n R : ℕ) := Facet n × Shift n R

variable {n R : ℕ} {D : ℕ → ℕ} {M v : ℝ}

def offset (b : Shift n R) (i : Fin 3) : ℚ := ((b i).val:ℚ)/n-R

noncomputable section

def position (z : Code n R) : MatrixPose :=
  (matrixOf (facetCenter z.1),fun i => (offset z.2 i:ℝ))

def motion (A : Tick n → Code n R) (a : Tick n) := position (A a)

theorem in_box (hn : 0 < n) (z : Code n R) : position z ∈ boxOf R := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨matrix_mem (facet_inside hn _ (facet_marked _)),?_,?_⟩
  · intro i
    change -(R:ℝ) ≤ (offset z.2 i:ℝ)
    unfold offset
    push_cast
    linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) (z.2 i).val) p.le]
  · intro i
    change (offset z.2 i:ℝ) ≤ R
    have b : ((z.2 i).val:ℝ) ≤ 2*R*n := by exact_mod_cast Nat.le_of_lt_succ (z.2 i).isLt
    unfold offset
    push_cast
    linarith [(div_le_iff₀ p).mpr b]

theorem round_shift (hn : 0 < n) {p : P} (hp : p ∈ cube R) :
    ∃ b : Shift n R, Near p (fun k => (offset b k:ℝ)) (step n) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have y (i : Fin 3) : 0 ≤ p i+(R:ℝ) := by
    have a : -(R:ℝ) ≤ p i := hp.1 i
    linarith
  let b (i : Fin 3) := ⌊(p i+(R:ℝ))*n⌋₊
  have bound (i : Fin 3) : b i ≤ 2*R*n := by
    have a : p i ≤ (R:ℝ) := hp.2 i
    have k : (b i:ℝ) ≤ (p i+R)*n := Nat.floor_le (mul_nonneg (y i) pos.le)
    have h := k.trans (mul_le_mul_of_nonneg_right
      (show p i+(R:ℝ) ≤ 2*R by linarith) pos.le)
    exact_mod_cast h
  refine ⟨fun i => ⟨b i,Nat.lt_succ_of_le (bound i)⟩,?_⟩
  intro i
  have a : (b i:ℝ) ≤ (p i+R)*n := Nat.floor_le (mul_nonneg (y i) pos.le)
  have c : (p i+(R:ℝ))*n < (b i:ℝ)+1 := Nat.lt_floor_add_one _
  simp only [offset,step,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,abs_le]
  constructor <;> field_simp <;> linarith

theorem angle (hn : 0 < n) {j : Facet n} {A : Mat}
    (ha : A ∈ cell (orientations hn) j) (i k : Fin 3) :
    |A i k-matrixOf (facetCenter j) i k| ≤ 2*step n := by
  obtain ⟨q,hq,rfl⟩ := ha
  have a := facet_inside hn j hq
  have b := facet_inside hn j (facet_marked j)
  have d := step_nonneg n
  have z : (0:P) ∈ box := by simp [box]
  have ez : (Pi.single k (1:ℝ):P) ∈ box := by
    fin_cases k <;> norm_num [box,Pi.single_apply]
  have tr (p : P) : Near p p (step n/2) := fun i => by simp; positivity
  have r := (orientations hn).radius j q hq
  have hi := difference_error d a b r ez z (tr _) (tr _) i
  have lo := difference_error d a b r z ez (tr _) (tr _) i
  change ‖quat q - quat (facetCenter j)‖ ≤ _ at r
  change rot q _ i - rot q _ i ≤ rot (facetCenter j) _ i - rot (facetCenter j) _ i + _ at hi lo
  simp only [← matrix_action a,← matrix_action b,mulVec_zero,Pi.zero_apply,
    mulVec_single_one,col_apply] at hi lo
  rw [abs_le]
  constructor <;> linarith

def rounds (hn : 0 < n) (g : MatrixPose) (z : Code n R) :=
  g.1 ∈ cell (orientations hn) z.1 ∧ Near g.2 (position z).2 (step n)

theorem choose_pose (hn : 0 < n) {g : MatrixPose} (h : g ∈ boxOf R) :
    ∃ z : Code n R, rounds hn g z := by
  obtain ⟨j,hj⟩ := cell_cover (orientations hn) h.1
  obtain ⟨b,hb⟩ := round_shift hn h.2
  exact ⟨(j,b),hj,hb⟩

variable {hn : 0 < n} {z : Code n R} {g : MatrixPose}

theorem change (h : rounds hn g z) (i : Axis) :
    |coord g i-coord (position z) i| ≤ 2*step n := by
  rcases i with ⟨i,_|k⟩
  · exact (h.2 i).trans (by linarith [step_nonneg n])
  · exact angle hn h.1 i k

theorem near_site (h : rounds hn g z) {i : Index n} {x : P} (hx : x ∈ cubeAt n i) :
    Near (applyPose g ((2:ℝ) • x)) (place (position z) i) (5*step n) := by
  have a := rounding (material hn) (orientations hn) (i:=i) (p:=x) hx h.1 g.2
  intro k
  have b := abs_le.mp (a k)
  have c := abs_le.mp (h.2 k)
  change |applyPose (g.1,g.2) ((2:ℝ) • x) k -
    applyPose (center (orientations hn) z.1,(position z).2) ((2:ℝ) • (material hn).site i) k| ≤ _
  simp only [applyPose,Pi.add_apply,Padded.error] at b ⊢
  rw [abs_le]
  constructor <;> linarith

theorem speed {F : Motion} {A : Tick n → Code n R} (h : respects D F)
    (ha : ∀ a, rounds hn (F (node hn a)) (A a)) :
    pace hn D (motion A) := by
  intro j a b i
  have x := abs_le.mp (change (ha a) i)
  have y := abs_le.mp (change (ha b) i)
  have d := abs_le.mp (h j.val (node hn a) (node hn b) i)
  unfold motion
  rw [abs_le]
  constructor <;> linarith

theorem encode (hn : 0 < n) (hm : 0 < M) (h : timed M v R D) :
    ∃ (S : Finset (Index n)) (A : Tick n → Code n R),
      Discrete.connected S ∧ v ≤ count S ∧ pace hn D (motion A) ∧
      sites M (5*step n) S (motion A) := by
  classical
  obtain ⟨B,hb,k,hv,F,f,d,en,ex,l⟩ := h
  choose A ha using fun a => choose_pose hn (f (node hn a))
  let U := (material hn).occupied B
  let S := U.toFinite.toFinset
  have eq : (S : Set (Index n)) = U := U.toFinite.coe_toFinset
  have mem (i : S) : ∃ x ∈ B, x ∈ cubeAt n i.val := by
    have t : i.val ∈ (S : Set (Index n)) := i.property
    rw [eq] at t
    exact t
  refine ⟨S,A,(Discrete.linked_iff hn S).mpr (eq.symm ▸ (material hn).occupied_linked hb k),
    hv.trans ?_,speed d ha,?_,?_,?_⟩
  · have u := Grow.mono ((material hn).body_covered hb) ((material hn).raw_compact U)
    change vol B ≤ vol ((material hn).raw U) at u
    rw [cover_vol hn,← eq,ncard_coe_finset] at u
    exact mul_le_mul_of_nonneg_left u (by norm_num)
  · intro i
    obtain ⟨x,hx,hp⟩ := mem i
    have a := near_site (ha 0) (i:=i.val) (x:=x) hp
    rw [first] at a
    have e := en _ (mem_image_of_mem (fun p : P => (2:ℝ) • p) hx)
    simpa only [zero_add,motion] using start_near a (e:=0) ⟨e.1,(Padded.initial hm _).2.1 e⟩
  · intro i
    obtain ⟨x,hx,hp⟩ := mem i
    have a := near_site (ha (Fin.last n)) (i:=i.val) (x:=x) hp
    rw [last] at a
    have e := ex _ (mem_image_of_mem (fun p : P => (2:ℝ) • p) hx)
    simpa only [zero_add,motion] using (perturb a M 0).2.2 ((Padded.initial hm _).2.2 e)
  · intro t i
    obtain ⟨x,hx,hp⟩ := mem i
    have a := near_site (ha t) (i:=i.val) (x:=x) hp
    have e := (l (node hn t)).2 _ (mem_image_of_mem (fun p : P => (2:ℝ) • p) hx)
    simpa only [zero_add,motion] using (perturb a M 0).1 ((Padded.initial hm _).1 e)

#print axioms in_box
#print axioms round_shift
#print axioms angle
#print axioms choose_pose
#print axioms change
#print axioms near_site
#print axioms speed
#print axioms encode

end
end OrourkeSofa.Remote.PoseSamples
