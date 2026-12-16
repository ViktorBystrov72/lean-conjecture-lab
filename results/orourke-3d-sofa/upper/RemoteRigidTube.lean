import RemoteSwitchPath

/-!
# Equality in the diameter estimate fixes the tube rotations

Use the point at the mean station of a longest chord in any square
tube pose. Attaining 33 forces a vertical chord and a point over
the opposite vertex at exactly its middle height. The resulting
two nonparallel vectors determine the local rotation.
-/

namespace OrourkeSofa.Remote.RigidTube

open Set Matrix Limit Transfer Compression ClosedTransfer Filter Topology
noncomputable section

variable {g t : MatrixPose} {B : Set P} {p q r : P} {M : ℝ}

def vecAt (g : MatrixPose) (p q : P) := applyPose g q - applyPose g p

theorem action (g : MatrixPose) (p q : P) : vecAt g p q = g.1 *ᵥ (q-p) := by
  rw [vecAt,applyPose,applyPose,add_sub_add_right_eq_sub,mulVec_sub]

theorem scalar (p q : P) (i : Fin 3) : Continuous (fun g => vecAt g p q i) :=
  (projected q i).sub (projected p i)

theorem unit (hm : 0 < M) (h : g ∈ legal M B) (lo : g ∈ lower B) (up : g ∈ upper B)
    (hp : p ∈ B) (hq : q ∈ B) :
    (vecAt g p q 0)^2 ≤ 1 ∧ (vecAt g p q 2)^2 ≤ 1 := by
  have a := (walls hm _).mp (h.2 p hp)
  have b := (walls hm _).mp (h.2 q hq)
  simp only [vecAt,Pi.sub_apply]
  have sq {x : ℝ} (l : -1 ≤ x) (r : x ≤ 1) : x^2 ≤ 1 := by
    simpa using sq_coord (abs_le.mpr ⟨l,r⟩)
  constructor <;> apply sq <;>
    linarith only [a.1,b.1,a.2.2.2.1,b.2.2.2.1,lo p hp,lo q hq,up p hp,up q hq]

theorem sum_sq (h : g.1 ∈ SO) (p q : P) :
    (vecAt g p q 0)^2+(vecAt g p q 1)^2+(vecAt g p q 2)^2 = sqDist p q :=
  rigid_pose h p q

/-- There is a midpoint witness in material coordinates, and the
diameter must be parallel to the square tube in this placement. -/
theorem vertical (hm : 41 < 4*M^2) (pos : 0 < M) (pass : physicalContinuum M B)
    (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (eq : sqDist p q = 33)
    (h : g ∈ legal M B) (lo : g ∈ lower B) (up : g ∈ upper B) :
    vecAt g p q 0 = 0 ∧ vecAt g p q 2 = 0 ∧ (vecAt g p q 1)^2 = 33 ∧
    ∃ r ∈ B, sqDist p r = 41/4 ∧ sqDist q r = 41/4 := by
  let y := fun x => applyPose g x 1
  have c : Continuous y := (continuous_apply 1).comp
    (Opposition.action_cont.comp (continuous_const.prodMk continuous_id))
  have m : (y p+y q)/2 ∈ y '' B := by
    have k := hb.isPreconnected.image y c.continuousOn
    rcases le_total (y p) (y q) with e|e
    · exact k.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ⟨by linarith,by linarith⟩
    · exact k.Icc_subset (mem_image_of_mem _ hq) (mem_image_of_mem _ hp)
        ⟨by linarith,by linarith⟩
  obtain ⟨r,hr,he⟩ := m
  have a := (sum_sq h.1 p q).trans eq
  have z : (vecAt g p q 1)^2 ≤ 33 := by
    linarith only [a,sq_nonneg (vecAt g p q 0),sq_nonneg (vecAt g p q 2)]
  have pm : vecAt g p r 1 = vecAt g p q 1/2 := by
    change y r-y p = (y q-y p)/2
    linarith
  have qm : vecAt g q r 1 = -(vecAt g p q 1)/2 := by
    change y r-y q = -(y q-y p)/2
    linarith
  have near {x : P} (hx : x ∈ B) (s : (vecAt g x r 1)^2 = (vecAt g p q 1)^2/4) :
      sqDist x r ≤ (vecAt g p q 1)^2/4+2 := by
    obtain ⟨u,v⟩ := unit pos h lo up hx hr
    linarith only [sum_sq h.1 x r,u,v,s]
  have j := near hp (by rw [pm]; ring)
  have k := near hq (by rw [qm]; ring)
  have cut := local_test (l:=3) (k:=3) pos pass hp hq hr
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  unfold Compression.weighted OrourkeSofa.Separation.den at cut
  have full : (vecAt g p q 1)^2 = 33 := by linarith only [z,cut,j,k,eq]
  have h₀ := sq_nonneg (vecAt g p q 0)
  have h₂ := sq_nonneg (vecAt g p q 2)
  exact ⟨sq_eq_zero_iff.mp (by linarith only [a,full,h₀,h₂]),
    sq_eq_zero_iff.mp (by linarith only [a,full,h₀,h₂]),
    full,r,hr,by linarith only [z,cut,j,k,eq],by linarith only [z,cut,j,k,eq]⟩

/-- The same third point has the same absolute coordinates at
every switch, regardless of which pose first supplied it. -/
theorem vertex (hm : 0 < M) (h : g ∈ legal M B) (lo : g ∈ lower B) (up : g ∈ upper B)
    (hp : p ∈ B) (hr : r ∈ B) (u : vecAt g p q 0 = 0) (v : vecAt g p q 2 = 0)
    (w : (vecAt g p q 1)^2 = 33) (a : sqDist p r = 41/4) (b : sqDist q r = 41/4) :
    vecAt g p r 1 = vecAt g p q 1/2 ∧ (vecAt g p r 0)^2 = 1 ∧ (vecAt g p r 2)^2 = 1 := by
  have j := (sum_sq h.1 p r).trans a
  have k := (sum_sq h.1 q r).trans b
  have e (i) : vecAt g q r i = vecAt g p r i - vecAt g p q i := by
    simp only [vecAt,Pi.sub_apply]
    ring
  rw [e 0,e 1,e 2,u,v] at k
  have nz : vecAt g p q 1 ≠ 0 := by intro he; rw [he] at w; norm_num at w
  have mid : vecAt g p r 1 = vecAt g p q 1/2 := by
    apply mul_left_cancel₀ nz
    linarith only [k,j]
  rw [mid] at j
  obtain ⟨i,l⟩ := unit hm h lo up hp hr
  exact ⟨mid,by linarith,by linarith⟩

theorem fixed_planar {a b x z : ℝ} (ha : 0 < a) (unit : a^2+b^2 = 1)
    (hx : x^2 = 1) (hz : z^2 = 1) (act : a*x+b*z = x) : a = 1 ∧ b = 0 := by
  have eq : b^2 = (1-a)^2 := by
    have h : (b*z)^2 = ((1-a)*x)^2 := congrArg (· ^ 2) (by linarith : b*z = (1-a)*x)
    rwa [mul_pow,mul_pow,hx,hz,mul_one,mul_one] at h
  have e : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith only [unit,eq] : a*(a-1) = 0)).resolve_left ha.ne')
  exact ⟨e,sq_eq_zero_iff.mp (by linarith [congrArg (· ^ 2) e])⟩

theorem rigid {R : Mat} {d u : P} (hr : R ∈ SO) (h₀ : 0 < R 0 0) (h₂ : 0 < R 2 2)
    (pd : R *ᵥ d = d) (pu : R *ᵥ u = u) (dx : d 0 = 0) (dz : d 2 = 0)
    (dy : (d 1)^2 = 33) (ux : (u 0)^2 = 1) (uz : (u 2)^2 = 1) : R = 1 := by
  have non : d 1 ≠ 0 := by intro e; rw [e] at dy; norm_num at dy
  have x := congrFun pd 0
  have y := congrFun pd 1
  have z := congrFun pd 2
  simp [mulVec,dotProduct,Fin.sum_univ_succ,dx,dz] at x y z
  have a : R 0 1 = 0 := x.resolve_right non
  have b : R 1 1 = 1 := mul_right_cancel₀ non (y.trans (one_mul _).symm)
  have c : R 2 1 = 0 := z.resolve_right non
  have col (i : Fin 3) := congrArg (fun A : Mat => A 1 i) (left_rot hr)
  have f := col 0
  have g := col 2
  simp [Matrix.mul_apply,Fin.sum_univ_succ,a,b,c] at f g
  have row (i : Fin 3) := congrArg (fun A : Mat => A i i) (right_rot hr)
  have j := row 0
  have k := row 2
  simp [Matrix.mul_apply,Fin.sum_univ_succ,a,c] at j k
  have l := congrFun pu 0
  have m := congrFun pu 2
  simp [mulVec,dotProduct,Fin.sum_univ_succ,a,c] at l m
  obtain ⟨u₀,v₀⟩ := fixed_planar (b:=R 0 2) h₀ (by linarith only [j]) ux uz l
  obtain ⟨u₂,v₂⟩ := fixed_planar (b:=R 2 0) h₂ (by linarith only [k]) uz ux
    (by linarith only [m])
  ext i e
  fin_cases i <;> fin_cases e <;> simp [a,b,c,f,g,u₀,v₀,u₂,v₂]

theorem local_square {f : MatrixPose → ℝ} (cf : Continuous f) (e : f g ≠ 0) :
    ∀ᶠ t in 𝓝 g, (f t)^2 = (f g)^2 → f t = f g := by
  have h : f g + f g ≠ 0 := by intro a; apply e; linarith
  filter_upwards [((cf.add (continuous_const (y:=f g))).tendsto g).eventually
    (eventually_ne_nhds h)] with t ht
  intro a
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith only [a] : (f t-f g)*(f t+f g) = 0)).resolve_right ht)

theorem relative {p q : P} (hg : g.1 ∈ SO) (e : vecAt t p q = vecAt g p q) :
    (t.1*g.1ᵀ) *ᵥ vecAt g p q = vecAt g p q := by
  rw [action, mulVec_mulVec,Matrix.mul_assoc,left_rot hg,mul_one]
  simpa only [action] using e

theorem diagonal (hg : g.1 ∈ SO) (i : Fin 3) :
    ∀ᶠ t in 𝓝 g, 0 < (t.1*g.1ᵀ) i i := by
  have c : Continuous (fun t : MatrixPose => t.1*g.1ᵀ) := continuous_fst.mul continuous_const
  exact ((c.matrix_elem i i).tendsto g).eventually (lt_mem_nhds (by rw [right_rot hg]; simp))

/-- Switch rotations are locally constant even when the passage
itself oscillates between the two arms infinitely many times. -/
theorem isolated (hm : 41 < 4*M^2) (pos : 0 < M) (pass : physicalContinuum M B)
    (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (eq : sqDist p q = 33) :
    SwitchPath.isolated M B := by
  intro g hg
  by_cases sw : g ∈ lower B ∩ upper B
  · obtain ⟨a,b,c,r,hr,pr,qr⟩ := vertical hm pos pass hb hp hq eq hg sw.1 sw.2
    obtain ⟨d,e,f⟩ := vertex pos hg sw.1 sw.2 hp hr a b c pr qr
    have nz {x k : ℝ} (h : x^2 = k) (hk : 0 < k) : x ≠ 0 := by
      intro i
      rw [i] at h
      linarith
    filter_upwards [diagonal hg.1 0,diagonal hg.1 2,
      local_square (scalar p q 1) (nz c (by norm_num)),
      local_square (scalar p r 0) (nz e (by norm_num)),
      local_square (scalar p r 2) (nz f (by norm_num))] with t h₀ h₂ hy hx hz
    intro ht lo up
    obtain ⟨a',b',c',_⟩ := vertical hm pos pass hb hp hq eq ht lo up
    obtain ⟨d',e',f'⟩ := vertex pos ht lo up hp hr a' b' c' pr qr
    have y := hy (c'.trans c.symm)
    have x := hx (e'.trans e.symm)
    have z := hz (f'.trans f.symm)
    have i : vecAt t p q = vecAt g p q := by
      funext j
      fin_cases j
      · exact a'.trans a.symm
      · exact y
      · exact b'.trans b.symm
    have k : vecAt t p r = vecAt g p r := by
      funext j
      fin_cases j
      · exact x
      · exact d'.trans ((congrArg (· / 2) y).trans d.symm)
      · exact z
    have h := rigid (SO.mul_mem ht.1 (transpose_mem hg.1)) h₀ h₂
      (relative hg.1 i) (relative hg.1 k) a b c e f
    simpa only [Matrix.mul_assoc,left_rot hg.1,mul_one,one_mul] using
      congrArg (fun T : Mat => T*g.1) h
  · filter_upwards [((lower_closed B).inter (upper_closed B)).isOpen_compl.mem_nhds sw] with t ht
    exact fun _ lo up => (ht ⟨lo,up⟩).elim

open Distant
variable {N : ℝ}

set_option maxHeartbeats 800000 in
theorem strict_bound (hc : IsCompact B) (hb : B.Nonempty)
    (strict : ∀ p ∈ B, ∀ q ∈ B, sqDist p q < 33) :
    ∃ D : ℝ, 0 ≤ D ∧ D < Real.sqrt 33 ∧ diameterSqLE B (D^2) := by
  let F := fun t : P × P => sqDist t.1 t.2
  have c : Continuous F := by unfold F sqDist; fun_prop
  obtain ⟨t,ht,h⟩ := (hc.prod hc).exists_isMaxOn (hb.prod hb) c.continuousOn
  have pos : 0 ≤ F t := by unfold F sqDist; positivity
  have small : F t < 33 := strict t.1 ht.1 t.2 ht.2
  refine ⟨Real.sqrt (F t),Real.sqrt_nonneg _,Real.sqrt_lt_sqrt pos small,?_⟩
  rw [Real.sq_sqrt pos]
  exact fun x hx y hy => h (show (x,y) ∈ B ×ˢ B from ⟨hx,hy⟩)

/-- No volume assumption or numerical input, including at equality. -/
theorem distant_class (m : Real.sqrt 33 ≤ M) (n : Real.sqrt 33-2 ≤ N)
    (hc : IsCompact B) (hb : IsConnected B) (pass : travels M B) : travels N B := by
  rcases le_total N M with h|h
  · exact shorter hc hb n h pass
  obtain ⟨pos,hm⟩ := room_of_target (N:=M) (by linarith) le_rfl
  have k := relax pass
  have bound := connected_diameter hb pos hm k
  by_cases eq : ∃ p ∈ B, ∃ q ∈ B, sqDist p q = 33
  · obtain ⟨p,hp,q,hq,e⟩ := eq
    obtain ⟨g,t,en,ex,path⟩ := pass
    exact SwitchPath.lengthen_path pos h hc hb.nonempty (isolated hm pos k hb hp hq e)
      en ex path (fun i => split_slabs pos (source_bound m hb k) (path.somePath_mem i))
  · obtain ⟨D,hd,small,db⟩ := strict_bound hc hb.nonempty (fun p hp q hq =>
      lt_of_le_of_ne (bound p hp q hq) (fun he => eq ⟨p,hp,q,hq,he⟩))
    exact Transfer.transfer hc hb.nonempty db hd (small.trans_le m)
      (pos.trans_le h) (by linarith) pass

theorem equal_class (m : Real.sqrt 33 ≤ M) : physicalVolumes M = physicalVolumes 6 := by
  refine Subset.antisymm ?_ (volume_inclusion (by linarith))
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,distant_class m (by linarith [gap_length (le_refl (6:ℝ))]) hc hb pass,rfl⟩

theorem series (m : Real.sqrt 33 ≤ M) :
    IsLUB (physicalVolumes M) V ∧ (V ∈ physicalVolumes M ↔ V ∈ physicalVolumes 6) := by
  rw [equal_class m]
  exact ⟨(distant_turns le_rfl).1,Iff.rfl⟩

#print axioms action
#print axioms scalar
#print axioms unit
#print axioms sum_sq
#print axioms vertical
#print axioms vertex
#print axioms fixed_planar
#print axioms rigid
#print axioms local_square
#print axioms relative
#print axioms diagonal
#print axioms isolated
#print axioms strict_bound
#print axioms distant_class
#print axioms equal_class
#print axioms series

end
end OrourkeSofa.Remote.RigidTube
