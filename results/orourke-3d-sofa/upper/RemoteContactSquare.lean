import RemoteCompression

/-!
# A four-corner test for a contact configuration at gaps of at least four

Doubled coordinates on the middle section range over [0,2].
A convex combination of the four chord tests excludes the center
strips. At a remaining point, just one chord suffices.
-/

namespace OrourkeSofa.Remote.ContactSquare

open Set Transfer Compression Limit
noncomputable section

def side (x s : ℝ) := s^2-3*(x-s)^2
def other (x s : ℝ) := side (2-x) (1-s)
def mix (t x s : ℝ) := (1-t)*side x s+t*other x s
def gain (a b : ℝ) := 8*(a+b)+(a+b)^2-3*(a-b)^2

variable {x z s t c d u v a b A B C D : ℝ}

theorem edge (hx : x ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) 1) :
    -2 ≤ side x s ∧ (-1 < side x s ∨ -2*s^2 ≤ side x s) := by
  have h : -1 < side x s ∨ -2*s^2 ≤ side x s := by
    unfold side
    rcases le_total s x with e|e
    · left
      have j : (x-s)^2 ≤ (1/3:ℝ)^2 := by apply sq_le_sq' <;> linarith [hx.2,hs.1]
      linarith [sq_nonneg s]
    · right
      linarith only [mul_nonneg hx.1 (show 0 ≤ 2*s-x by linarith [hx.1])]
  refine ⟨?_,h⟩
  rcases h with h|h
  · linarith
  · have j : s^2 ≤ 1^2 := by apply sq_le_sq' <;> linarith [hs.1,hs.2]
    linarith

theorem corner (hx : x ∈ Icc (0:ℝ) (1/3)) (hz : z ∈ Icc (0:ℝ) (1/3))
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ A) (hit : 2*(c^2+d^2) < 3+A) : 0 < 3+A+side x c+side z d := by
  obtain ⟨e,f⟩ := edge hx hc
  obtain ⟨i,j⟩ := edge hz hd
  rcases f with f|f <;> rcases j with j|j <;> linarith

theorem center (x : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : -1 ≤ mix ((3*x-1)/4) x s := by
  unfold mix other side
  linarith only [sq_nonneg (x-1),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]

theorem choose (hx : x ∈ Icc (0:ℝ) 2) :
    ∃ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, -2 ≤ mix t x s := by
  rcases le_total x (1/3) with e|e
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,fun s hs => ?_⟩
    simpa [mix] using (edge ⟨hx.1,e⟩ hs).1
  rcases le_total x (5/3) with f|f
  · exact ⟨(3*x-1)/4,⟨by linarith,by linarith⟩,fun s hs => by linarith [center x hs]⟩
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,fun s hs => ?_⟩
    have a : 2-x ∈ Icc (0:ℝ) (1/3) := ⟨by linarith [hx.2],by linarith⟩
    have b : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    simpa [mix,other] using (edge a b).1

def missed (x z c d u v A B C D : ℝ) : Prop :=
  3+D+side x c+side z d ≤ 0 ∧
  3+B+side x v+other z d ≤ 0 ∧
  3+A+other x c+side z u ≤ 0 ∧
  3+C+other x v+other z u ≤ 0

theorem weighted {r : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (h : missed x z c d u v A B C D) :
    3 + ((1-r)*mix t x c + r*mix t x v) + ((1-t)*mix r z d + t*mix r z u) +
      (1-t)*(1-r)*D + (1-t)*r*B + t*(1-r)*A + t*r*C ≤ 0 := by
  obtain ⟨pq,ps,rq,rs⟩ := h
  have t' := sub_nonneg.mpr ht.2
  have r' := sub_nonneg.mpr hr.2
  unfold mix
  linarith only [
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t' r') pq,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t' hr.1) ps,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1 r') rq,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1 hr.1) rs]

theorem no_strip (hx : 1/3 < x) (hx' : x ≤ 5/3) (hz : z ∈ Icc (0:ℝ) 2)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : 0 < A) (hb : 0 < B) (hg : 0 < C) (hp : 0 ≤ D) (h : missed x z c d u v A B C D) : False := by
  let t := (3*x-1)/4
  have tp : 0 < t := by unfold t; linarith
  have ts : t ≤ 1 := by unfold t; linarith
  obtain ⟨r,hr,m⟩ := choose hz
  have h₀ := weighted ⟨tp.le,ts⟩ hr h
  have h₁ : 0 < (1-r)*A+r*C := by
    rcases hr.1.eq_or_lt with e|e
    · rw [← e]; simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) ha.le) (mul_pos e hg)
  have cx : -1 ≤ mix t x c := center x hc
  have vx : -1 ≤ mix t x v := center x hv
  linarith only [h₀,mul_pos tp h₁,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ts) (sub_nonneg.mpr hr.2)) hp,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ts) hr.1) hb.le,
    mul_le_mul_of_nonneg_left cx (sub_nonneg.mpr hr.2),mul_le_mul_of_nonneg_left vx hr.1,
    mul_le_mul_of_nonneg_left (m d hd) (sub_nonneg.mpr ts),mul_le_mul_of_nonneg_left (m u hu) tp.le]

def corners (c d u v A B C D : ℝ) : Prop :=
  2*(c^2+d^2) < 3+D ∧
  2*(v^2+(1-d)^2) < 3+B ∧
  2*((1-c)^2+u^2) < 3+A ∧
  2*((1-v)^2+(1-u)^2) < 3+C

theorem covered (hx : x ∈ Icc (0:ℝ) 2) (hz : z ∈ Icc (0:ℝ) 2)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : 0 < A) (hb : 0 < B) (hg : 0 < C) (hp : 0 ≤ D)
    (hit : corners c d u v A B C D) (h : missed x z c d u v A B C D) : False := by
  have xx : x ∈ Icc (0:ℝ) (1/3) ∨ 2-x ∈ Icc (0:ℝ) (1/3) := by
    rcases le_or_gt x (1/3) with e|e
    · exact Or.inl ⟨hx.1,e⟩
    have f : 5/3 < x := lt_of_not_ge (fun g => no_strip e g hz hc hd hu hv ha hb hg hp h)
    exact Or.inr ⟨by linarith [hx.2],by linarith⟩
  have zz : z ∈ Icc (0:ℝ) (1/3) ∨ 2-z ∈ Icc (0:ℝ) (1/3) := by
    rcases le_or_gt z (1/3) with e|e
    · exact Or.inl ⟨hz.1,e⟩
    have rev : missed z x d c v u B A C D := by
      obtain ⟨p,q,r,s⟩ := h
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have f : 5/3 < z := lt_of_not_ge (fun g => no_strip e g hx hd hc hv hu hb ha hg hp rev)
    exact Or.inr ⟨by linarith [hz.2],by linarith⟩
  have flip {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 1-s ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  obtain ⟨pq,ps,rq,rs⟩ := h
  obtain ⟨i,j,k,l⟩ := hit
  rcases xx with e|e <;> rcases zz with f|f
  · exact (corner e f hc hd hp i).not_ge pq
  · exact (corner e f hv (flip hd) hb.le j).not_ge ps
  · exact (corner e f (flip hc) hu ha.le k).not_ge rq
  · exact (corner e f (flip hv) (flip hu) hg.le l).not_ge rs

theorem bonus (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    6*(a+b) ≤ gain a b := by
  unfold gain
  linarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2),mul_nonneg hb.1 (sub_nonneg.mpr hb.2),
    mul_nonneg ha.1 hb.1]

theorem margins (hc : c ∈ Icc (1/5:ℝ) 1) (hd : d ∈ Icc (1/5:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (diag : 2*(c^2+d^2) < 3) (left : 1/20 ≤ a) (right : 1/20 ≤ b)
    (both : 1/5 ≤ a+b) : corners c d u v (gain a 0) (gain 0 b) (gain a b) 0 := by
  have z : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have e {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : s^2 ≤ 1^2 ∧ (1-s)^2 ≤ 1^2 := by
    constructor <;> apply sq_le_sq' <;> linarith [hs.1,hs.2]
  have f {s : ℝ} (hs : s ∈ Icc (1/5:ℝ) 1) : (1-s)^2 ≤ (4/5:ℝ)^2 := by
    apply sq_le_sq' <;> linarith [hs.1,hs.2]
  exact ⟨by linarith only [diag],by linarith only [(e hv).1,f hd,bonus z hb,right],
    by linarith only [f hc,(e hu).1,bonus ha z,left],
    by linarith only [(e hv).2,(e hu).2,bonus ha hb,both]⟩

/-- The third argument is measured down from z = 1. -/
def point (x y z : ℝ) : P := ![x,y,1-z]

def blocks (K : Set P) (M c d u v a b i j : ℝ) : Prop :=
  point 0 (1-i) d ∈ K ∧ point c (M+1+j) 0 ∈ K ∧
  point 1 (1-a) u ∈ K ∧ point v (M+1+b) 1 ∈ K

def marks (K : Set P) (c d u v a b : ℝ) := blocks K 4 c d u v a b 0 0

def extra (M a b : ℝ) := M^2-16+2*M*(a+b)+(a+b)^2-3*(a-b)^2

variable {M i j : ℝ} {K : Set P} {g : MatrixPose} {p q h : P}

theorem extra_le (hm : 4 ≤ M) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    M^2-16+6*(a+b) ≤ extra M a b := by
  have e := mul_nonneg (sub_nonneg.mpr hm) (add_nonneg ha.1 hb.1)
  have f := bonus ha hb
  unfold gain at f
  unfold extra
  linarith only [e,f]

theorem middle (hm : 4 ≤ M) (hk : IsConnected K) (hg : g ∈ legal M K)
    (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h : blocks (applyPose g '' K) M c d u v a b i j) :
    ∃ x ∈ Icc (0:ℝ) 2, ∃ z ∈ Icc (0:ℝ) 2,
      point (x/2) (1+M/2) (z/2) ∈ applyPose g '' K := by
  have cont : Continuous (applyPose g) := Opposition.action_cont.comp
    (continuous_const.prodMk continuous_id)
  have conn := hk.image (applyPose g) cont.continuousOn
  have sub : 1+M/2 ∈ (fun p : P => p 1) '' (applyPose g '' K) :=
    (conn.isPreconnected.image _ (continuous_apply 1).continuousOn).ordConnected.out
      (mem_image_of_mem _ h.1) (mem_image_of_mem _ h.2.1)
      (show 1+M/2 ∈ Icc (1-i) (M+1+j) by constructor <;> linarith)
  obtain ⟨w,hw,eq⟩ := sub
  have leg : corridor M w := by
    obtain ⟨p,hp,rfl⟩ := hw
    exact hg.2 p hp
  change w 1 = 1+M/2 at eq
  obtain ⟨x,_,_,z,l,r⟩ := (corridor_iff_pos (by linarith : 0 < M) _).mp leg
  have lo := l.resolve_right (by linarith)
  have high := r.resolve_left (by linarith)
  refine ⟨2*w 0,⟨by linarith,by linarith⟩,2*(1-w 2),⟨by linarith,by linarith⟩,?_⟩
  have e : point (2*w 0/2) (1+M/2) (2*(1-w 2)/2) = w := by
    funext n
    fin_cases n
    · change 2*w 0/2 = w 0
      ring
    · exact eq.symm
    · change 1-2*(1-w 2)/2 = w 2
      ring
  rwa [e]

theorem near (hM : 4 ≤ M) {j k m : ℝ} (hj : j ∈ Icc (0:ℝ) 1)
    (hk : k ∈ Icc 0 (M+2)) (hm : m ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 2) (hz : z ∈ Icc (0:ℝ) 2) :
    sqDist (point j k m) (point (x/2) (1+M/2) (z/2)) < M^2 := by
  change (x/2-j)^2+(1+M/2-k)^2+(1-z/2-(1-m))^2 < M^2
  have h₀ : (x/2-j)^2 ≤ 1^2 := by apply sq_le_sq' <;> linarith [hx.1,hx.2,hj.1,hj.2]
  have h₁ : (1+M/2-k)^2 ≤ (1+M/2)^2 := by apply sq_le_sq' <;> linarith [hk.1,hk.2]
  have h₂ : (1-z/2-(1-m))^2 ≤ 1^2 := by apply sq_le_sq' <;> linarith [hz.1,hz.2,hm.1,hm.2]
  linarith only [h₀,h₁,h₂,sq_nonneg (M-4),hM]

theorem disk (hm : 0 < M) (pass : physicalContinuum M K) (hg : g ∈ legal M K)
    (hp : p ∈ applyPose g '' K) (hq : q ∈ applyPose g '' K) (hh : h ∈ applyPose g '' K)
    (i : sqDist p h < M^2) (j : sqDist q h < M^2) :
    4*sqDist p q - 13 - 6*(sqDist p h+sqDist q h) ≤ 0 := by
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  obtain ⟨h,hh,rfl⟩ := hh
  simp only [rigid_pose hg.1] at i j ⊢
  have bound := local_test (l:=2) (k:=2) hm pass hp hq hh i j
    (by norm_num) (by norm_num) (by norm_num)
  unfold Compression.weighted OrourkeSofa.Separation.den at bound
  linarith only [bound]

theorem section_witness (hM : 4 ≤ M) (hk : IsConnected K) (pass : physicalContinuum M K)
    (hg : g ∈ legal M K) (hm : blocks (applyPose g '' K) M c d u v a b i j)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 2, ∃ z ∈ Icc (0:ℝ) 2, missed x z c d u v
      (extra M a j) (extra M i b) (extra M a b) (extra M i j) := by
  obtain ⟨x,hx,z,hz,hh⟩ := middle hM hk hg hi.1 hj.1 hm
  obtain ⟨hp,hq,hr,hs⟩ := hm
  have lo {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) : 1-y ∈ Icc 0 (M+2) :=
    ⟨by linarith [h.2],by linarith [h.1]⟩
  have up {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) : M+1+y ∈ Icc 0 (M+2) :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have e : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have f : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have p := near hM e (lo hi) hd hx hz
  have q := near hM hc (up hj) e hx hz
  have r := near hM f (lo ha) hu hx hz
  have s := near hM hv (up hb) f hx hz
  have pos : 0 < M := by linarith
  refine ⟨x,hx,z,hz,?_⟩
  have pq := disk pos pass hg hp hq hh p q
  have ps := disk pos pass hg hp hs hh p s
  have rq := disk pos pass hg hr hq hh r q
  have rs := disk pos pass hg hr hs hh r s
  have eq (l m n r s t : ℝ) : sqDist (point l m n) (point r s t) =
      (r-l)^2+(s-m)^2+((1-t)-(1-n))^2 := rfl
  simp only [eq] at pq ps rq rs
  unfold missed other side extra
  exact ⟨by linarith only [pq],by linarith only [ps],by linarith only [rq],by linarith only [rs]⟩

theorem forced_corner (hM : 4 ≤ M) (hk : IsConnected K) (pass : physicalContinuum M K)
    (hg : g ∈ legal M K) (hm : blocks (applyPose g '' K) M c d u v a b i j)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1)
    (pos : 4 < M ∨ (0 < a ∧ 0 < b)) :
    ¬ corners c d u v (extra M a j) (extra M i b) (extra M a b) (extra M i j) := by
  obtain ⟨x,hx,z,hz,h⟩ := section_witness hM hk pass hg hm hc hd hu hv ha hb hi hj
  have e : 0 ≤ M^2-16 := by nlinarith
  have p : 0 < M^2-16 ∨ (0 < a ∧ 0 < b) := pos.imp_left (by intro; nlinarith)
  intro hit
  refine covered hx hz hc hd hu hv ?_ ?_ ?_ ?_ hit h
  · rcases p with h|h <;> linarith [extra_le hM ha hj,ha.1,hj.1]
  · rcases p with h|h <;> linarith [extra_le hM hi hb,hi.1,hb.1]
  · rcases p with h|h <;> linarith [extra_le hM ha hb,ha.1,hb.1]
  · linarith [extra_le hM hi hj,hi.1,hj.1]

/-- Above four, one of the four cross-chords must be long
in both transverse directions relative to its height excess. -/
theorem alternatives (hM : 4 < M) (hk : IsConnected K) (pass : physicalContinuum M K)
    (hg : g ∈ legal M K) (hm : blocks (applyPose g '' K) M c d u v a b i j)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1) :
    M^2-13+6*(i+j) ≤ 2*(c^2+d^2) ∨ M^2-13+6*(i+b) ≤ 2*(v^2+(1-d)^2) ∨
    M^2-13+6*(a+j) ≤ 2*((1-c)^2+u^2) ∨ M^2-13+6*(a+b) ≤ 2*((1-v)^2+(1-u)^2) := by
  by_contra! h
  apply forced_corner hM.le hk pass hg hm hc hd hu hv ha hb hi hj (.inl hM)
  exact ⟨by linarith [extra_le hM.le hi hj],by linarith [extra_le hM.le hi hb],
    by linarith [extra_le hM.le ha hj],by linarith [extra_le hM.le ha hb]⟩

theorem unit_squares {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : s^2 ≤ 1 ∧ (1-s)^2 ≤ 1 := by
  have h := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  constructor <;> linarith [hs.1,hs.2]

theorem block_limit (hM : 4 ≤ M) (hk : IsConnected K) (pass : physicalContinuum M K)
    (hg : g ∈ legal M K) (hm : blocks (applyPose g '' K) M c d u v a b i j)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1) : M^2 ≤ 17 := by
  rcases hM.eq_or_lt with e|e
  · rw [← e]; norm_num
  rcases alternatives e hk pass hg hm hc hd hu hv ha hb hi hj with w|w|w|w <;>
    linarith [unit_squares hc,unit_squares hd,unit_squares hu,unit_squares hv,ha.1,hb.1,hi.1,hj.1]

theorem end_case (hM : 17 ≤ M^2) (pos : 0 < M) (hk : IsConnected K) (pass : physicalContinuum M K)
    (hg : g ∈ legal M K) (hm : blocks (applyPose g '' K) M c d u v a b i j)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1) :
    M^2 = 17 ∧ i = 0 ∧ j = 0 ∧ c = 1 ∧ d = 1 := by
  have e : 4 < M := by nlinarith
  have h := alternatives e hk pass hg hm hc hd hu hv ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩ hi hj
  have f {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : s^2 ≤ s :=
    by linarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  rcases h with w|w|w|w
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [f hc,f hd,hc.2,hd.2,hi.1,hj.1]
  · linarith [unit_squares hv,unit_squares hd,hi.1,hb.1]
  · linarith [unit_squares hc,unit_squares hu,ha.1,hj.1]
  · linarith [unit_squares hv,unit_squares hu,ha.1,hb.1]

theorem unavoidable (hk : IsConnected K) (pass : physicalContinuum 4 K)
    (hg : g ∈ legal 4 K) (hm : marks (applyPose g '' K) c d u v a b)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    ¬ corners c d u v (gain a 0) (gain 0 b) (gain a b) 0 := by
  have z : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h := forced_corner le_rfl hk pass hg hm hc hd hu hv ⟨ha.1.le,ha.2⟩
    ⟨hb.1.le,hb.2⟩ z z (.inr ⟨ha.1,hb.1⟩)
  norm_num [extra,gain] at h ⊢
  exact h

/-- Only the first-order balance is needed. The other two transverse
coordinates can be anywhere in the square. -/
theorem exclude (hk : IsConnected K) (pass : physicalContinuum 4 K)
    (hg : g ∈ legal 4 K) (hm : marks (applyPose g '' K) c d u v a b)
    (hc : c ∈ Icc (1/5:ℝ) 1) (hd : d ∈ Icc (1/5:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (diag : 2*(c^2+d^2) < 3) (balance : c/a+d/b ≤ 4) : False := by
  have c' : c ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  have d' : d ∈ Icc (0:ℝ) 1 := ⟨by linarith [hd.1],hd.2⟩
  refine unavoidable hk pass hg hm c' d' hu hv ha hb
    (margins hc hd hu hv ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩ diag ?_ ?_ ?_)
  · linarith [hc.1,(div_le_iff₀ ha.1).mp
      (show c/a ≤ 4 by linarith [div_nonneg d'.1 hb.1.le])]
  · linarith [hd.1,(div_le_iff₀ hb.1).mp
      (show d/b ≤ 4 by linarith [div_nonneg c'.1 ha.1.le])]
  · have h : c*b+d*a ≤ 4*(a*b) := by
      rw [div_add_div _ _ ha.1.ne' hb.1.ne'] at balance
      linarith only [(div_le_iff₀ (mul_pos ha.1 hb.1)).mp balance]
    have e := mul_le_mul_of_nonneg_right hc.1 hb.1.le
    have f := mul_le_mul_of_nonneg_right hd.1 ha.1.le
    apply le_of_mul_le_mul_right _ (show 0 < a+b from add_pos ha.1 hb.1)
    linarith only [e,f,h,sq_nonneg (a-b)]

theorem central (hk : IsConnected K) (pass : physicalContinuum 4 K)
    (hg : g ∈ legal 4 K) (hm : marks (applyPose g '' K) c d u v a b)
    (hc : c ∈ Icc (3/10:ℝ) (7/10)) (hd : d ∈ Icc (3/10:ℝ) (7/10))
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (balance : c/a+d/b ≤ 4) : False := by
  have h {s : ℝ} (hs : s ∈ Icc (3/10:ℝ) (7/10)) : s^2 ≤ (7/10:ℝ)^2 := by
    apply sq_le_sq' <;> linarith [hs.1,hs.2]
  exact exclude hk pass hg hm ⟨by linarith [hc.1],by linarith [hc.2]⟩
    ⟨by linarith [hd.1],by linarith [hd.2]⟩ hu hv ha hb (by linarith [h hc,h hd]) balance

#print axioms edge
#print axioms corner
#print axioms center
#print axioms choose
#print axioms weighted
#print axioms no_strip
#print axioms covered
#print axioms bonus
#print axioms margins
#print axioms extra_le
#print axioms middle
#print axioms near
#print axioms disk
#print axioms section_witness
#print axioms forced_corner
#print axioms alternatives
#print axioms unit_squares
#print axioms block_limit
#print axioms end_case
#print axioms unavoidable
#print axioms exclude
#print axioms central

end
end OrourkeSofa.Remote.ContactSquare
