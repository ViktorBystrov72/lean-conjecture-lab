import Mathlib.Analysis.Convex.PathConnected
import RemoteTransfer

/-!
# A gate obstruction for a square tube, including tied first contacts

The contact selected by a closed cover of a connected body need not be
the material point selected by an equilibrium measure. All coordinates
here are world coordinates of a single placement.
-/

namespace OrourkeSofa.Remote.TiedEndpoint

open Set Transfer
noncomputable section

variable {B : Set P} {M X Z a b k s h g d t D : ℝ} {p : P}

def lower (B : Set P) : Prop := (∃ p ∈ B, p 1 ≤ 1) ∧ (∃ p ∈ B, 1 < p 1)
def upper (M : ℝ) (B : Set P) : Prop := (∃ p ∈ B, p 1 < M+1) ∧ (∃ p ∈ B, M+1 ≤ p 1)
def core (p : P) : Prop := p 0 ∈ Icc (0 : ℝ) 1 ∧ p 2 ∈ Icc (0 : ℝ) 1

theorem lower_gate (hm : 0 < M) (c : IsPreconnected B) (legal : ∀ p ∈ B, corridor M p)
    (cross : lower B) : ∃ p ∈ B, p 1 = 1 ∧ core p := by
  obtain ⟨⟨p,hp,l⟩,q,hq,u⟩ := cross
  have wall (v : P) (h : v ∈ B) (r : 1 < v 1) : 0 ≤ v 0 :=
    ((walls hm _).mp (legal v h)).2.2.2.2.1.resolve_right (not_le.mpr r)
  have sub : B ⊆ {v | v 1 ≤ 1} ∪ {v | 1 ≤ v 1 ∧ 0 ≤ v 0} := by
    intro v hv
    rcases le_or_gt (v 1) 1 with e|e
    · exact Or.inl e
    · exact Or.inr ⟨e.le,wall v hv e⟩
  obtain ⟨r,hr,e,f,j⟩ := isPreconnected_closed_iff.mp c _ _
    (isClosed_le (continuous_apply 1) continuous_const)
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le continuous_const (continuous_apply 0))) sub
    ⟨p,hp,l⟩ ⟨q,hq,u.le,wall q hq u⟩
  obtain ⟨x,_,_,z,_,w⟩ := (walls hm _).mp (legal r hr)
  have y : r 1 = 1 := le_antisymm e f
  exact ⟨r,hr,y,⟨j,x⟩,z,w.resolve_left (by linarith)⟩

theorem upper_gate (hm : 0 < M) (c : IsPreconnected B) (legal : ∀ p ∈ B, corridor M p)
    (cross : upper M B) : ∃ p ∈ B, p 1 = M+1 ∧ core p := by
  obtain ⟨⟨p,hp,l⟩,q,hq,u⟩ := cross
  have wall (v : P) (h : v ∈ B) (r : v 1 < M+1) : v 2 ≤ 1 :=
    ((walls hm _).mp (legal v h)).2.2.2.2.2.resolve_left (not_le.mpr r)
  have sub : B ⊆ {v | M+1 ≤ v 1} ∪ {v | v 1 ≤ M+1 ∧ v 2 ≤ 1} := by
    intro v hv
    rcases le_or_gt (M+1) (v 1) with e|e
    · exact Or.inl e
    · exact Or.inr ⟨e.le,wall v hv e⟩
  obtain ⟨r,hr,e,f,j⟩ := isPreconnected_closed_iff.mp c _ _
    (isClosed_le continuous_const (continuous_apply 1))
    ((isClosed_le (continuous_apply 1) continuous_const).inter
      (isClosed_le (continuous_apply 2) continuous_const)) sub
    ⟨q,hq,u⟩ ⟨p,hp,l.le,wall p hp l⟩
  obtain ⟨x,_,_,z,w,_⟩ := (walls hm _).mp (legal r hr)
  have y : r 1 = M+1 := le_antisymm f e
  exact ⟨r,hr,y,⟨w.resolve_right (by linarith),x⟩,z,j⟩

def width (a b : ℝ) : ℝ := (|a| + |b|)/2

theorem square (a b : ℝ) (hh : |h| ≤ 1/2) (hg : |g| ≤ 1/2) :
    |a*h + b*g| ≤ width a b := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  unfold width
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg a),
    mul_le_mul_of_nonneg_left hg (abs_nonneg b)]

/-- The section functional is constant along the axis of the infinite tube.
The two transverse columns can have any roll. -/
def sectionValue (v : P) (u w t : ℝ) := u*v 0+w*v 2-t*v 1

def tube (B : Set P) (base axis v w : P) : Prop :=
  ∀ p ∈ B, ∃ l h g : ℝ, (∀ i, p i = base i + l*axis i + h*v i + g*w i) ∧
    |h| ≤ 1/2 ∧ |g| ≤ 1/2

theorem support {base axis v w : P} {u r : ℝ}
    (frame : tube B base axis v w) (slope : sectionValue axis u r t = 0)
    (hp : p ∈ B) :
    |sectionValue p u r t - sectionValue base u r t| ≤
      width (sectionValue v u r t) (sectionValue w u r t) := by
  obtain ⟨l,h,g,pos,hh,hg⟩ := frame p hp
  refine le_trans (le_of_eq (congrArg abs ?_)) (square _ _ hh hg)
  unfold sectionValue at *
  rw [pos 0,pos 1,pos 2]
  linarith only [congrArg (fun x => l*x) slope]

/-- The same direction must pass both gates. Taking all nonnegative
weights couples the two coordinates of the horizontal sections. -/
theorem two_gates {base axis v w : P} {u r : ℝ}
    (hm : 0 < M) (c : IsPreconnected B) (legal : ∀ p ∈ B, corridor M p)
    (l : lower B) (j : upper M B) (frame : tube B base axis v w)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (slope : sectionValue axis u r t = 0) :
    -t-sectionValue base u r t ≤ width (sectionValue v u r t) (sectionValue w u r t) ∧
    sectionValue base u r t+t*(M+1)-u-r ≤
        width (sectionValue v u r t) (sectionValue w u r t) ∧
    M*t ≤ u+r+2*width (sectionValue v u r t) (sectionValue w u r t) := by
  obtain ⟨p,hp,y,x,z⟩ := lower_gate hm c legal l
  obtain ⟨q,hq,y',x',z'⟩ := upper_gate hm c legal j
  have a := (abs_le.mp (support frame slope hp)).2
  have b := (abs_le.mp (support frame slope hq)).1
  unfold sectionValue at a b ⊢
  rw [y] at a
  rw [y'] at b
  have X := mul_nonneg hu x.1
  have Z := mul_nonneg hr z.1
  have X' := mul_le_mul_of_nonneg_left x'.2 hu
  have Z' := mul_le_mul_of_nonneg_left z'.2 hr
  exact ⟨by linarith,by linarith,by linarith⟩

def bridge (X Z a b k s d h g : ℝ) : P :=
  ![-X + a*d + b/s*h - k*a/s*g, 1+k*d+s*g, Z+b*d-a/s*h-k*b/s*g]

def diamond (B : Set P) (X Z a b k s : ℝ) : Prop :=
  ∀ p ∈ B, ∃ d h g, p = bridge X Z a b k s d h g ∧ |h|+|g| ≤ 1/Real.sqrt 2

def threshold (a b k s : ℝ) := max b (a/k)/(Real.sqrt 2*s)

theorem identity (hs : 0 < s) (unit : s^2+k^2 = 1)
    (pos : p = bridge X Z a b k s d h g) (level : p 1 = 1) :
    s^2*(X+p 0) = a*d+s*b*h := by
  subst p
  change 1+k*d+s*g = 1 at level
  change s^2*(X+(-X+a*d+b/s*h-k*a/s*g)) = _
  field_simp
  linarith only [congrArg (fun x => a*d*x) unit,congrArg (fun x => k*a*x) level]

theorem shear (hk : 0 < k) (hs : 0 < s) (unit : s^2+k^2 = 1)
    (pos : p = bridge X Z a b k s d h g) :
    p 0+X-a/k*(p 1-1) = (b*h-a/k*g)/s := by
  subst p
  change -X+a*d+b/s*h-k*a/s*g+X-a/k*(1+k*d+s*g-1) = _
  field_simp
  linarith only [congrArg (fun x => a*g*x) unit]

theorem diamond_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hs : 0 < s)
    (small : |h|+|g| ≤ 1/Real.sqrt 2) :
    (b*h-a/k*g)/s ≤ threshold a b k s := by
  let m := max b (a/k)
  have pos : 0 ≤ m := hb.trans (le_max_left _ _)
  have h₀ := mul_le_mul_of_nonneg_left (le_abs_self h) hb
  have h₁ := mul_le_mul_of_nonneg_right (show b ≤ m from le_max_left _ _) (abs_nonneg h)
  have g₀ := mul_le_mul_of_nonneg_left (neg_le_abs g) (div_nonneg ha hk.le)
  have g₁ := mul_le_mul_of_nonneg_right (show a/k ≤ m from le_max_right _ _) (abs_nonneg g)
  have e := mul_le_mul_of_nonneg_left small pos
  rw [← mul_div_assoc,mul_one] at e
  rw [threshold,← div_div]
  change _ ≤ m / Real.sqrt 2 / s
  exact div_le_div_of_nonneg_right (by linarith) hs.le

theorem margin (hm : 0 < M) (c : IsPreconnected B) (legal : ∀ p ∈ B, corridor M p)
    (l : lower B) (frame : diamond B X Z a b k s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hs : 0 < s) (unit : s^2+k^2 = 1) :
    X ≤ threshold a b k s := by
  obtain ⟨p,hp,y,x,_⟩ := lower_gate hm c legal l
  obtain ⟨d,h,g,pos,small⟩ := frame p hp
  have e := shear hk hs unit pos
  rw [y,sub_self,mul_zero,sub_zero] at e
  exact (le_add_of_nonneg_left x.1).trans (e.le.trans (diamond_bound ha hb hk hs small))

theorem tied (hm : 0 < M) (c : IsPreconnected B) (legal : ∀ p ∈ B, corridor M p)
    (l : lower B) (frame : diamond B X Z a b k s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hs : 0 < s) (unit : s^2+k^2 = 1)
    (offset : X = a*(D-1)+b/(Real.sqrt 2*s)-1) (roll : a/k ≤ b) :
    a*(D-1) ≤ 1 := by
  have e := margin hm c legal l frame ha hb hk hs unit
  rw [threshold,max_eq_left roll,offset] at e
  linarith

/-- A deficit in the gate inequality controls transverse deviations. -/
theorem loss (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hs : 0 < s)
    (unit : s^2+k^2 = 1) (pos : p = bridge X Z a b k s d h g)
    (small : |h|+|g| ≤ 1/Real.sqrt 2) (y : p 1 = 1) :
    (max b (a/k)-b)*|h| + (max b (a/k)-a/k)*|g| + s*p 0 ≤
      s*(threshold a b k s-X) := by
  have e := shear hk hs unit pos
  rw [y,sub_self,mul_zero,sub_zero,eq_div_iff hs.ne'] at e
  have pos' : 0 ≤ max b (a/k) := hb.trans (le_max_left _ _)
  have m := mul_le_mul_of_nonneg_left small pos'
  rw [← mul_div_assoc,mul_one] at m
  have ht : s*threshold a b k s = max b (a/k)/Real.sqrt 2 := by
    rw [threshold,← div_div,mul_div_cancel₀ _ hs.ne']
  rw [mul_sub,ht]
  linarith only [m,e,mul_le_mul_of_nonneg_left (le_abs_self h) hb,
    mul_le_mul_of_nonneg_left (neg_le_abs g) (div_nonneg ha hk.le)]

theorem rigidity (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hs : 0 < s)
    (unit : s^2+k^2 = 1) (pos : p = bridge X Z a b k s d h g)
    (small : |h|+|g| ≤ 1/Real.sqrt 2) (y : p 1 = 1) (x : 0 ≤ p 0)
    (eq : X = threshold a b k s) :
    p 0 = 0 ∧ (a/k < b → h = 1/Real.sqrt 2 ∧ g = 0) ∧
      (b < a/k → h = 0 ∧ g = -(1/Real.sqrt 2)) := by
  have e := loss ha hb hk hs unit pos small y
  rw [eq,sub_self,mul_zero] at e
  have hp := mul_nonneg (sub_nonneg.mpr (le_max_left b (a/k))) (abs_nonneg h)
  have gp := mul_nonneg (sub_nonneg.mpr (le_max_right b (a/k))) (abs_nonneg g)
  have xp := mul_nonneg hs.le x
  have x0 : p 0 = 0 := (mul_eq_zero.mp (show s*p 0 = 0 by linarith)).resolve_left hs.ne'
  have v := shear hk hs unit pos
  rw [y,x0,zero_add,sub_self,mul_zero,sub_zero,eq,threshold,← div_div,
    div_left_inj₀ hs.ne'] at v
  refine ⟨x0,?_,?_⟩
  · intro lt
    rw [max_eq_left lt.le] at e v
    have g0 : g = 0 := abs_eq_zero.mp
      ((mul_eq_zero.mp (show (b-a/k)*|g| = 0 by
        linarith [mul_nonneg (sub_nonneg.mpr lt.le) (abs_nonneg g)])).resolve_left
          (sub_pos.mpr lt).ne')
    have bp := lt_of_le_of_lt (div_nonneg ha hk.le) lt
    rw [g0,mul_zero,sub_zero] at v
    exact ⟨mul_left_cancel₀ bp.ne' (by rw [← v,mul_one_div]),g0⟩
  · intro lt
    rw [max_eq_right lt.le] at e v
    have h0 : h = 0 := abs_eq_zero.mp
      ((mul_eq_zero.mp (show (a/k-b)*|h| = 0 by
        linarith [mul_nonneg (sub_nonneg.mpr lt.le) (abs_nonneg h)])).resolve_left
          (sub_pos.mpr lt).ne')
    rw [h0,mul_zero,zero_sub] at v
    refine ⟨h0,mul_left_cancel₀ (lt_of_le_of_lt hb lt).ne' ?_⟩
    rw [mul_neg,mul_one_div]
    linarith

theorem empty_band (hm : 0 < M) (fit : corridor M p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hs : 0 < s) (unit : s^2+k^2 = 1)
    (pos : p = bridge X Z a b k s d h g) (small : |h|+|g| ≤ 1/Real.sqrt 2)
    (above : 1 < p 1) : X - threshold a b k s ≤ a/k*(p 1-1) := by
  have x := ((walls hm _).mp fit).2.2.2.2.1.resolve_right (not_le.mpr above)
  linarith only [x,shear hk hs unit pos,diamond_bound ha hb hk hs small]

/-- For a convex enclosure the two horizontal tests are also sufficient
to connect any two indicated points inside that enclosure and corridor.
This is a statement about a static set of points, not a rigid motion. -/
theorem gate_iff {C : Set P} {q : P} (hm : 0 < M) (conv : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (lp : corridor M p) (lq : corridor M q)
    (yp : p 1 ≤ 1) (yq : M+1 ≤ q 1) :
    JoinedIn (C ∩ {v | corridor M v}) p q ↔
    (∃ v ∈ C, v 1 = 1 ∧ core v) ∧ (∃ v ∈ C, v 1 = M+1 ∧ core v) := by
  constructor
  · intro path
    obtain ⟨K,_,conn,sub,i,j⟩ := Limit.Spans.of_path path
    have leg (r : P) (hr : r ∈ K) : corridor M r := (sub hr).2
    obtain ⟨r,hr,e⟩ := lower_gate hm conn.isPreconnected leg ⟨⟨p,i,yp⟩,q,j,by linarith⟩
    obtain ⟨u,hu,f⟩ := upper_gate hm conn.isPreconnected leg ⟨⟨p,i,by linarith⟩,q,j,yq⟩
    exact ⟨⟨r,(sub hr).1,e⟩,u,(sub hu).1,f⟩
  rintro ⟨⟨r,hr,er,xr,zr⟩,u,hu,eu,xu,zu⟩
  have lin (i : Fin 3) : IsLinearMap ℝ (fun v : P => v i) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have le (i : Fin 3) (a : ℝ) := convex_halfSpace_le (lin i) a
  have ge (i : Fin 3) (a : ℝ) := convex_halfSpace_ge (lin i) a
  let L : Set P := {v | v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1 ∧ 0 ≤ v 2 ∧ v 2 ≤ 1}
  have cl : Convex ℝ L :=
    (le 0 1).inter ((ge 1 0).inter ((le 1 1).inter ((ge 2 0).inter (le 2 1))))
  have cm : Convex ℝ {v | middleArm M v} :=
    (ge 0 0).inter ((le 0 1).inter ((ge 1 0).inter
      ((le 1 (M+2)).inter ((ge 2 0).inter (le 2 1)))))
  have cu : Convex ℝ {v | outlet M v} :=
    (ge 0 0).inter ((le 0 1).inter ((ge 1 (M+1)).inter ((le 1 (M+2)).inter (ge 2 0))))
  have lo : L ⊆ {v | corridor M v} := by
    rintro v ⟨x,y,y',z,z'⟩
    exact (walls hm _).mpr ⟨x,y,by linarith,z,Or.inr y',Or.inr z'⟩
  obtain ⟨px,py,_,pz,_,pt⟩ := (walls hm _).mp lp
  obtain ⟨qx,_,qy,qz,qt,_⟩ := (walls hm _).mp lq
  have left : JoinedIn (C ∩ L) p r :=
    .of_segment_subset ((conv.inter cl).segment_subset
      ⟨hp,px,py,yp,pz,pt.resolve_left (by linarith)⟩ ⟨hr,xr.2,by linarith,er.le,zr⟩)
  have mid : JoinedIn (C ∩ {v | middleArm M v}) r u :=
    .of_segment_subset ((conv.inter cm).segment_subset
      ⟨hr,xr.1,xr.2,by linarith,by linarith,zr⟩ ⟨hu,xu.1,xu.2,by linarith,by linarith,zu⟩)
  have right : JoinedIn (C ∩ {v | outlet M v}) u q :=
    .of_segment_subset ((conv.inter cu).segment_subset
      ⟨hu,xu.1,xu.2,eu.ge,by linarith,zu.1⟩
      ⟨hq,qt.resolve_right (by linarith),qx,yq,qy,qz⟩)
  refine JoinedIn.trans (y:=r) (left.mono ?_) (JoinedIn.trans (y:=u) (mid.mono ?_) (right.mono ?_))
  · exact fun _ h => ⟨h.1,lo h.2⟩
  · exact fun _ h => ⟨h.1,Or.inr (Or.inl h.2)⟩
  · exact fun _ h => ⟨h.1,Or.inr (Or.inr h.2)⟩

#print axioms lower_gate
#print axioms upper_gate
#print axioms square
#print axioms support
#print axioms two_gates
#print axioms identity
#print axioms shear
#print axioms diamond_bound
#print axioms margin
#print axioms tied
#print axioms loss
#print axioms rigidity
#print axioms empty_band
#print axioms gate_iff

end
end OrourkeSofa.Remote.TiedEndpoint
