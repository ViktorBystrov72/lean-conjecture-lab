import RemoteRigidTube

/-!
# Rigidity and a quadratic waist at the diameter bound

Work in any square tube containing the body. A chord of squared
length close to 33 has small transverse displacement, linear in
the deficit. At equality the bisector meets the body in one point.
-/

namespace OrourkeSofa.Remote.Pinch

open Set Limit Compression Transfer Filter Topology
noncomputable section

variable {B : Set P} {p q r b : P} {M : ℝ}

structure Tube (B : Set P) where
  x : P → ℝ
  y : P → ℝ
  z : P → ℝ
  cont : Continuous x
  width : ∀ a ∈ B, ∀ b ∈ B, |y b-y a| ≤ 1 ∧ |z b-z a| ≤ 1
  metric : ∀ a b, sqDist a b = (x b-x a)^2+(y b-y a)^2+(z b-z a)^2

theorem tube_exists (pass : physicalContinuum M B) : Nonempty (Tube B) := by
  obtain ⟨g,t,en,_,K⟩ := pass
  refine ⟨fun a => applyPose g a 0,fun a => applyPose g a 1,fun a => applyPose g a 2,
    (continuous_apply 0).comp
      (Opposition.action_cont.comp (continuous_const.prodMk continuous_id)),?_,
    fun a b => (rigid_pose K.left.1 a b).symm⟩
  intro a ha b hb
  obtain ⟨_,ya,ya',za,za'⟩ := en a ha
  obtain ⟨_,yb,yb',zb,zb'⟩ := en b hb
  constructor <;> rw [abs_le] <;> constructor <;> linarith

def offset (f : P → ℝ) (p q b : P) := f b - (f p+f q)/2

theorem loss {a b c : ℝ} (h : |b-a| ≤ 1) (u : |c-a| ≤ 1) (v : |c-b| ≤ 1) :
    3*|b-a|/4 ≤ 1-(c-(a+b)/2)^2 := by
  have ab : |c-(a+b)/2| ≤ 1-|b-a|/2 := by
    rw [abs_le] at u v ⊢
    rcases le_total a b with i|i
    · rw [abs_of_nonneg (sub_nonneg.mpr i)]
      constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr i)]
      constructor <;> linarith
  have d := pow_le_pow_left₀ (abs_nonneg _) ab 2
  rw [sq_abs] at d
  linarith only [d,mul_nonneg (abs_nonneg (b-a)) (sub_nonneg.mpr h)]

variable (T : Tube B)

theorem half (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) :
    ∃ r ∈ B, offset T.x p q r = 0 := by
  have v : (T.x p+T.x q)/2 ∈ T.x '' B := by
    have k := hb.isPreconnected.image T.x T.cont.continuousOn
    rcases le_total (T.x p) (T.x q) with e|e
    · exact k.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ⟨by linarith,by linarith⟩
    · exact k.Icc_subset (mem_image_of_mem _ hq) (mem_image_of_mem _ hp)
        ⟨by linarith,by linarith⟩
  obtain ⟨r,hr,e⟩ := v
  exact ⟨r,hr,sub_eq_zero.mpr e⟩

theorem distance (hp : p ∈ B) (hb : b ∈ B) : sqDist p b ≤ (T.x b-T.x p)^2+2 := by
  obtain ⟨u,v⟩ := T.width p hp b hb
  rw [T.metric]
  linarith only [sq_coord u,sq_coord v]

theorem section_bound (hm : 0 < M) (pass : physicalContinuum M B)
    (hp : p ∈ B) (hq : q ∈ B) (hb : b ∈ B)
    (u : sqDist p b < M^2) (v : sqDist q b < M^2) :
    2-(offset T.y p q b)^2-(offset T.z p q b)^2 ≤
      (33-sqDist p q)/8+(offset T.x p q b)^2 := by
  have a := local_test (l:=3) (k:=3) hm pass hp hq hb u v
    (by norm_num) (by norm_num) (by norm_num)
  unfold weighted OrourkeSofa.Separation.den at a
  rw [T.metric,T.metric,T.metric] at a
  rw [T.metric]
  unfold offset
  linarith only [a]

theorem near_half (hm : 41 < 4*M^2) (d : sqDist p q ≤ 33)
    (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B) (med : offset T.x p q r = 0) :
    sqDist p r < M^2 ∧ sqDist q r < M^2 := by
  have x : (T.x q-T.x p)^2 ≤ 33 := by
    rw [T.metric] at d
    linarith only [d,sq_nonneg (T.y q-T.y p),sq_nonneg (T.z q-T.z p)]
  have e : T.x r = (T.x p+T.x q)/2 := sub_eq_zero.mp med
  have a := distance T hp hr
  have b := distance T hq hr
  rw [e] at a b
  constructor <;> linarith only [a,b,x,hm]

theorem tilt (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) :
    6*(|T.y q-T.y p|+|T.z q-T.z p|) ≤ 33-sqDist p q := by
  obtain ⟨r,hr,m⟩ := half T hb hp hq
  obtain ⟨j,k⟩ := near_half T room (connected_diameter hb hm room pass p hp q hq) hp hq hr m
  have a := section_bound T hm pass hp hq hr j k
  rw [m] at a
  unfold offset at a
  obtain ⟨y,z⟩ := T.width p hp q hq
  obtain ⟨u,v⟩ := T.width p hp r hr
  obtain ⟨s,t⟩ := T.width q hq r hr
  linarith only [a,loss y u s,loss z v t]

theorem axial (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33) :
    T.y q = T.y p ∧ T.z q = T.z p ∧ (T.x q-T.x p)^2 = 33 := by
  have a := tilt T hm room pass hb hp hq
  have y : T.y q = T.y p := sub_eq_zero.mp (abs_eq_zero.mp
    (by linarith only [a,d,abs_nonneg (T.y q-T.y p),abs_nonneg (T.z q-T.z p)]))
  have z : T.z q = T.z p := sub_eq_zero.mp (abs_eq_zero.mp
    (by linarith only [a,d,abs_nonneg (T.y q-T.y p),abs_nonneg (T.z q-T.z p)]))
  rw [T.metric,y,z] at d
  exact ⟨y,z,by linarith⟩

theorem vertex (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hr : r ∈ B) (med : offset T.x p q r = 0) :
    |T.y r-T.y p| = 1 ∧ |T.z r-T.z p| = 1 := by
  obtain ⟨j,k⟩ := near_half T room d.le hp hq hr med
  have a := section_bound T hm pass hp hq hr j k
  obtain ⟨y,z,_⟩ := axial T hm room pass hc hp hq d
  rw [d,med] at a
  unfold offset at a
  rw [y,z] at a
  obtain ⟨u,v⟩ := T.width p hp r hr
  have one {x : ℝ} (h : |x| ≤ 1) (e : 1 ≤ x^2) : |x| = 1 :=
    le_antisymm h (le_of_sq_le_sq (by rw [sq_abs]; linarith) (abs_nonneg _))
  exact ⟨one u (by linarith only [a,sq_coord v]),one v (by linarith only [a,sq_coord u])⟩

theorem remaining {a b c : ℝ} (j : |c-a| = 1) (u : |b-a| ≤ 1) (v : |b-c| ≤ 1) :
    |b-c| = 1-|b-a| := by
  rw [abs_le] at u v
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp j with h|h
  · rw [abs_of_nonpos (show b-c ≤ 0 by linarith),abs_of_nonneg (show 0 ≤ b-a by linarith)]
    linarith
  · rw [abs_of_nonneg (show 0 ≤ b-c by linarith),abs_of_nonpos (show b-a ≤ 0 by linarith)]
    linarith

theorem waist (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hr : r ∈ B) (med : offset T.x p q r = 0) (hb : b ∈ B)
    (u : sqDist p b < M^2) (v : sqDist q b < M^2) :
    |T.y b-T.y r|+|T.z b-T.z r| ≤ (offset T.x p q b)^2 := by
  have a := section_bound T hm pass hp hq hb u v
  obtain ⟨y,z,_⟩ := axial T hm room pass hc hp hq d
  obtain ⟨s,t⟩ := vertex T hm room pass hc hp hq d hr med
  obtain ⟨j,k⟩ := T.width p hp b hb
  obtain ⟨l,m⟩ := T.width r hr b hb
  rw [remaining s j l,remaining t k m]
  have e {x : ℝ} (g : |x| ≤ 1) : x^2 ≤ |x| := by
    simpa only [← pow_two,sq_abs,mul_one] using mul_le_mul_of_nonneg_left g (abs_nonneg x)
  rw [d] at a
  unfold offset at a ⊢
  rw [y,z] at a
  linarith only [a,e j,e k]

theorem separate (h : sqDist p q = 0) : p = q := by
  unfold sqDist at h
  have a := sq_nonneg (q 0-p 0)
  have b := sq_nonneg (q 1-p 1)
  have c := sq_nonneg (q 2-p 2)
  ext i
  apply Eq.symm
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  fin_cases i
  · change (q 0-p 0)^2 = 0
    linarith
  · change (q 1-p 1)^2 = 0
    linarith
  · change (q 2-p 2)^2 = 0
    linarith

theorem equidistant (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33) (b : P) :
    sqDist p b = sqDist q b ↔ offset T.x p q b = 0 := by
  obtain ⟨y,z,x⟩ := axial T hm room pass hc hp hq d
  have ne : T.x q-T.x p ≠ 0 := by intro e; rw [e] at x; norm_num at x
  rw [← sub_eq_zero,T.metric,T.metric,y,z,
    show (T.x b-T.x p)^2+(T.y b-T.y p)^2+(T.z b-T.z p)^2-
      ((T.x b-T.x q)^2+(T.y b-T.y p)^2+(T.z b-T.z p)^2) =
        2*(T.x q-T.x p)*offset T.x p q b by unfold offset; ring]
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero two_ne_zero ne))

theorem singleton (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hr : r ∈ B) (med : offset T.x p q r = 0)
    (hb : b ∈ B) (center : offset T.x p q b = 0) : b = r := by
  obtain ⟨j,k⟩ := near_half T room d.le hp hq hb center
  have l := waist T hm room pass hc hp hq d hr med hb j k
  rw [center] at l
  have a := abs_nonneg (T.y b-T.y r)
  have c := abs_nonneg (T.z b-T.z r)
  have y : T.y b = T.y r := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  have z : T.z b = T.z r := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  have x : T.x b = T.x r := (sub_eq_zero.mp center).trans (sub_eq_zero.mp med).symm
  apply separate
  rw [T.metric,x,y,z]
  simp

theorem bisector (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33) :
    ∃! r, r ∈ B ∧ sqDist p r = sqDist q r := by
  obtain ⟨A⟩ := tube_exists pass
  obtain ⟨r,hr,med⟩ := half A hc hp hq
  have e := equidistant A hm room pass hc hp hq d
  exact ⟨r,⟨hr,(e r).mpr med⟩,fun b f =>
    singleton A hm room pass hc hp hq d hr med f.1 ((e b).mp f.2)⟩

theorem cut_point (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hr : r ∈ B) (m : sqDist p r = sqDist q r) :
    ¬IsPreconnected (B \ {r}) := by
  intro conn
  have a : sqDist p p = 0 := by simp [sqDist]
  have b : sqDist q q = 0 := by simp [sqDist]
  have c : sqDist q p = 33 := by rw [← d]; unfold sqDist; ring
  let f := fun u => sqDist p u-sqDist q u
  have cf : Continuous f := by unfold f sqDist; fun_prop
  have i : p ∈ B \ {r} := ⟨hp,fun (e : p = r) => by subst r; linarith⟩
  have j : q ∈ B \ {r} := ⟨hq,fun (e : q = r) => by subst r; linarith⟩
  have e : (0:ℝ) ∈ f '' (B \ {r}) :=
    (conn.image f cf.continuousOn).Icc_subset (mem_image_of_mem _ i)
      (mem_image_of_mem _ j) ⟨by unfold f; linarith,by unfold f; linarith⟩
  obtain ⟨x,hx,h⟩ := e
  exact hx.2 ((bisector hm room pass hc hp hq d).unique ⟨hx.1,sub_eq_zero.mp h⟩ ⟨hr,m⟩)

theorem station (bound : diameterSqLE B 33) (hp : p ∈ B) (hq : q ∈ B)
    (x : (T.x q-T.x p)^2 = 33) (hb : b ∈ B) (e : T.x b = T.x p) : b = p := by
  have a := bound b hb q hq
  rw [T.metric,e,x] at a
  have y : T.y q = T.y b := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [a,sq_nonneg (T.y q-T.y b),sq_nonneg (T.z q-T.z b)]))
  have z : T.z q = T.z b := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [a,sq_nonneg (T.y q-T.y b),sq_nonneg (T.z q-T.z b)]))
  have f := bound p hp q hq
  rw [T.metric,x,y,z] at f
  apply separate
  rw [T.metric,e]
  linarith only [f,sq_nonneg (T.y b-T.y p),sq_nonneg (T.z b-T.z p)]

theorem aligned {u v : P} (bound : diameterSqLE B 33) (hp : p ∈ B) (hq : q ∈ B)
    (x : (T.x q-T.x p)^2 = 33) (hu : u ∈ B) (hv : v ∈ B)
    (e : T.x v-T.x u = T.x q-T.x p) : u = p ∧ v = q := by
  have span {s t} (hs : s ∈ B) (ht : t ∈ B) : (T.x t-T.x s)^2 ≤ 33 := by
    have a := bound s hs t ht
    rw [T.metric] at a
    linarith only [a,sq_nonneg (T.y t-T.y s),sq_nonneg (T.z t-T.z s)]
  have a := span hp hv
  have b := span hu hq
  rw [show T.x v = T.x q-T.x p+T.x u by linarith only [e]] at a
  have j : T.x u = T.x p :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [a,b,x,sq_nonneg (T.x u-T.x p)]))
  exact ⟨station T bound hp hq x hu j,station T bound hq hp (by linarith only [x]) hv
    (by linarith only [j,e])⟩

theorem unique_pair {u v : P} (hm : 0 < M) (room : 41 < 4*M^2)
    (pass : physicalContinuum M B) (hc : IsConnected B)
    (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hu : u ∈ B) (hv : v ∈ B) (f : sqDist u v = 33) :
    (u = p ∧ v = q) ∨ (v = p ∧ u = q) := by
  obtain ⟨A⟩ := tube_exists pass
  have bound := connected_diameter hc hm room pass
  have x := (axial A hm room pass hc hp hq d).2.2
  have y := (axial A hm room pass hc hu hv f).2.2
  rcases mul_eq_zero.mp (show (A.x v-A.x u-(A.x q-A.x p))*
      (A.x v-A.x u+(A.x q-A.x p)) = 0 by linarith only [x,y]) with h|h
  · exact Or.inl (aligned A bound hp hq x hu hv (sub_eq_zero.mp h))
  · exact Or.inr (aligned A bound hp hq x hv hu (by linarith only [h]))

theorem lengths (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hr : r ∈ B) (m : sqDist p r = sqDist q r) :
    sqDist p r = 41/4 ∧ sqDist q r = 41/4 := by
  obtain ⟨A⟩ := tube_exists pass
  have a := (equidistant A hm room pass hc hp hq d r).mp m
  obtain ⟨u,v⟩ := vertex A hm room pass hc hp hq d hr a
  have x := (axial A hm room pass hc hp hq d).2.2
  have k : sqDist p r = 41/4 := by
    rw [A.metric,show A.x r = (A.x p+A.x q)/2 from sub_eq_zero.mp a,
      ← sq_abs (A.y r-A.y p),← sq_abs (A.z r-A.z p),u,v]
    linarith only [x]
  exact ⟨k,m.symm.trans k⟩

theorem boundary (hm : 0 < M) (room : 41 < 4*M^2) (pass : physicalContinuum M B)
    (hc : IsConnected B) (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (hr : r ∈ B) (m : sqDist p r = sqDist q r) : r ∉ interior B := by
  intro inside
  obtain ⟨u,v⟩ := lengths hm room pass hc hp hq d hr m
  let f := fun t : ℝ => onChord r p t
  have cf : Continuous f := by unfold f onChord; fun_prop
  have e : f 0 = r := by ext i; simp [f,onChord]
  have range : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ B ∧ sqDist p (f t) < M^2 ∧ sqDist q (f t) < M^2 := by
    have cp : Continuous (fun t => sqDist p (f t)) := by unfold sqDist; fun_prop
    have cq : Continuous (fun t => sqDist q (f t)) := by unfold sqDist; fun_prop
    filter_upwards [(cf.tendsto 0).eventually
      (mem_interior_iff_mem_nhds.mp (show f 0 ∈ interior B by rwa [e])),
      (cp.tendsto 0).eventually (gt_mem_nhds (show sqDist p (f 0) < M^2 by rw [e,u]; linarith)),
      (cq.tendsto 0).eventually (gt_mem_nhds (show sqDist q (f 0) < M^2 by rw [e,v]; linarith))]
      with t a b c
    exact ⟨a,b,c⟩
  obtain ⟨t,⟨ht,a,b⟩,l,h⟩ := (range.filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 16/41 from
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 16/41))))).exists
  have c := local_test (l:=3) (k:=3) hm pass hp hq ht a b
    (by norm_num) (by norm_num) (by norm_num)
  unfold weighted OrourkeSofa.Separation.den at c
  have j : sqDist p (f t)+sqDist q (f t) =
      (1-t)^2*sqDist p r+(1-t)*sqDist q r+t*sqDist p q-t*(1-t)*sqDist p r := by
    unfold f onChord sqDist
    ring
  rw [u,v,d] at j
  linarith only [j,c,d,mul_pos l (sub_pos.mpr h)]

theorem disconnected_interior (hm : 0 < M) (room : 41 < 4*M^2)
    (pass : physicalContinuum M B) (hc : IsConnected B)
    (hp : p ∈ B) (hq : q ∈ B) (d : sqDist p q = 33)
    (dense : B ⊆ closure (interior B)) : ¬IsPreconnected (interior B) := by
  intro conn
  obtain ⟨r,⟨hr,m⟩,_⟩ := bisector hm room pass hc hp hq d
  have a := boundary hm room pass hc hp hq d hr m
  apply cut_point hm room pass hc hp hq d hr m
  exact conn.subset_closure (fun b hb => ⟨interior_subset hb,fun (e : b = r) => a (e ▸ hb)⟩)
    (fun _ h => dense h.1)

#print axioms tube_exists
#print axioms loss
#print axioms half
#print axioms distance
#print axioms section_bound
#print axioms near_half
#print axioms tilt
#print axioms axial
#print axioms vertex
#print axioms remaining
#print axioms waist
#print axioms separate
#print axioms equidistant
#print axioms singleton
#print axioms bisector
#print axioms cut_point
#print axioms station
#print axioms aligned
#print axioms unique_pair
#print axioms lengths
#print axioms boundary
#print axioms disconnected_interior

end
end OrourkeSofa.Remote.Pinch
