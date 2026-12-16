import RemoteTimedLimit

/-!
# One translation box and one list of slopes

Clipping the two axial coordinates preserves every schedule, even
with no margin in the inequalities. A single computable box works
independently of the schedule, the target and the resolution.
-/

namespace OrourkeSofa.Remote.TimedBox

open Set Matrix Filter Topology Schedule CompactFamily Clamp Limit TimedLimit TimedPassage

def radius (M : ℚ) : ℕ := ⌈M⌉₊+15

noncomputable section

variable {M : ℚ} {v : ℝ} {R : ℕ} {D : ℕ → ℕ} {F : Motion} {B : Set P}

theorem material (s : B ⊆ box) {p : P} (hp : p ∈ copyAt 2 B) : sqDist 0 p ≤ 13^2 := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := s hx
  simp only [sqDist,Pi.zero_apply,sub_zero,Pi.smul_apply,smul_eq_mul]
  linarith only [pow_le_pow_left₀ a b 2,pow_le_pow_left₀ c d 2,pow_le_pow_left₀ e f 2]

theorem nonexpanding (g t : MatrixPose) (i : Axis) :
    |coord (clip 13 g) i-coord (clip 13 t) i| ≤ |coord g i-coord t i| := by
  rcases i with ⟨k,_|j⟩
  · fin_cases k
    · exact (abs_max_sub_max_le_max (-13) (g.2 0) (-13) (t.2 0)).trans
        (max_le (by simp) le_rfl)
    · exact le_rfl
    · exact (abs_min_sub_min_le_max (13+1) (g.2 2) (13+1) (t.2 2)).trans
        (max_le (by simp) le_rfl)
  · exact le_rfl

theorem shorten (h : respects D F) : respects D (fun t => clip 13 (F t)) :=
  fun j s t i => (nonexpanding _ _ _).trans (h j s t i)

theorem fixed (hm : 0 < (M:ℝ)) (s : B ⊆ box) (hb : B.Nonempty)
    {g : MatrixPose} (k : g ∈ legal M (copyAt 2 B)) : clip 13 g ∈ boxOf (radius M) := by
  obtain ⟨p,hp⟩ := hb.image (fun p => (2:ℝ) • p)
  have b (i) := abs_le.mp (rotated_bound (by norm_num) (material s hp) k.1 i)
  obtain ⟨x,y,w,z,_⟩ := (corridor_iff_pos hm _).mp (k.2 p hp)
  simp only [applyPose,Pi.add_apply] at x y w z
  have up : (M:ℝ)+15 ≤ (radius M:ℝ) := by
    unfold radius
    push_cast
    exact add_le_add_left (by exact_mod_cast Nat.le_ceil M) _
  refine ⟨k.1,?_,?_⟩
  · intro i
    fin_cases i
    · exact le_trans (by linarith : -(radius M:ℝ) ≤ -13) (le_max_left _ _)
    · exact (by linarith [(b 1).2] : -(radius M:ℝ) ≤ g.2 1)
    · exact le_min (by linarith) (by linarith [(b 2).2] : -(radius M:ℝ) ≤ g.2 2)
  · intro i
    fin_cases i
    · exact max_le (by linarith) (by linarith [(b 0).1] : g.2 0 ≤ (radius M:ℝ))
    · exact (by linarith [(b 1).1] : g.2 1 ≤ (radius M:ℝ))
    · exact (min_le_left _ _).trans (by linarith : (13:ℝ)+1 ≤ radius M)

theorem uniform (hm : 0 < (M:ℝ)) (h : timed M v R D) : timed M v (radius M) D := by
  obtain ⟨C,s,k,b,G,_,d,en,ex,l⟩ := h
  refine ⟨C,s,k,b,fun t => clip 13 (G t),fun t => fixed hm s k.nonempty (l t),shorten d,?_,?_,?_⟩
  · exact fun p hp => (preserves (M:=M) (by norm_num) (material s hp) (l 0).1).1 (en p hp)
  · exact fun p hp => (preserves (by norm_num) (material s hp) (l 1).1).2.1 (ex p hp)
  · exact fun t => ⟨(l t).1,fun p hp =>
      (preserves (by norm_num) (material s hp) (l t).1).2.2 ((l t).2 p hp)⟩

theorem monotone {E : ℕ → ℕ} (h : timed M v R D) (le : D ≤ E) : timed M v R E := by
  obtain ⟨C,s,k,b,G,f,d,p⟩ := h
  refine ⟨C,s,k,b,G,f,?_,p⟩
  intro j a c i
  refine (d j a c i).trans ?_
  simp only [test,add_zero]
  have l := le j
  gcongr

theorem dyadic (hm : 0 < (M:ℝ)) (hv : 0 ≤ v) :
    timed M v R D ↔ ∀ k : ℕ, v ≤ (TimedLimit.score M R D (2^k):ℝ) := by
  rw [timed_iff hm hv]
  have t : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact ⟨fun h k => h.trans (bound (by positivity : 0 < (2:ℕ)^k)),fun h =>
    ge_of_tendsto ((converges hm R D).comp t) (Eventually.of_forall h)⟩

theorem single (hm : 0 < (M:ℝ)) (hv : 0 ≤ v) :
    v ∈ physicalVolumes M ↔ ∃ D, timed M v (radius M) D := by
  rw [← VolumeSets.enough hm hv,Schedule.criterion hm]
  exact ⟨by rintro ⟨_,D,t⟩; exact ⟨D,uniform hm t⟩,by rintro ⟨D,t⟩; exact ⟨_,D,t⟩⟩

theorem ordinary (hm : 0 < (M:ℝ)) {x : ℚ} (hx : 0 ≤ x) :
    (x:ℝ) ∈ physicalVolumes M ↔
      ∃ D, ∀ k : ℕ, TimedCarve.search M x (radius M) D (2^k) := by
  have h : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  simp only [single hm h,dyadic hm h,TimedCarve.equivalent,compare,test_iff h]

theorem six :
    Distant.V ∈ physicalVolumes 6 ↔
      ∃ D, ∀ k : ℕ, TimedCarve.search 6 (trial (2^k)) 21 D (2^k) := by
  have hm : (0:ℝ) < ((6:ℚ):ℝ) := by norm_num
  have p : 0 ≤ Distant.V := by
    have e := (TimedPassage.floor (show 0 < 1 by decide)).1
    exact le_trans (by unfold trial; positivity) e
  have a := single hm p
  rw [show radius 6 = 21 by decide,Rat.cast_ofNat] at a
  rw [a]
  refine exists_congr fun D => ?_
  have q (k : ℕ) : 0 ≤ (trial (2^k):ℝ) := by unfold trial; positivity
  have e := timed_iff (R:=21) (D:=D) hm p
  rw [Rat.cast_ofNat] at e
  rw [e]
  simp only [TimedCarve.equivalent,compare,test_iff (q _)]
  refine ⟨fun h k => (TimedPassage.floor (by positivity : 0 < (2:ℕ)^k)).1.trans
    (h.trans (bound (by positivity))),?_⟩
  have t : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact fun h => le_of_tendsto_of_tendsto (distant_limit.comp t)
    ((converges hm 21 D).comp t) (Eventually.of_forall h)

#print axioms material
#print axioms nonexpanding
#print axioms shorten
#print axioms fixed
#print axioms uniform
#print axioms monotone
#print axioms dyadic
#print axioms single
#print axioms ordinary
#print axioms six

end
end OrourkeSofa.Remote.TimedBox
