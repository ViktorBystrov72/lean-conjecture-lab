module

public import ConjectureLab.Pack18.Minimum
public import ConjectureLab.Pack18.RackGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# From a centered packing to eighteen distinct nearest marks

Square coordinates and angles range over the reals. A mark minimizes distance
in the square's own frame. Ties require no equivariant choice because a symmetry
transports an already chosen minimizing label to another minimizer.
-/
@[expose] public section
namespace ConjectureLab.Pack18
open Angle

abbrev Mark := Fin 21
abbrev Point := ℝ × ℝ

noncomputable def mark (i : Mark) : Point :=
  ((Rack.mx i:ℝ)/Rack.D, (Rack.my i:ℝ)/Rack.D)

noncomputable def gauge (c s x y : ℝ) := max |c*x+s*y| |c*y-s*x|

theorem spin_gauge (c s x y : ℝ) : gauge (-s) c x y = gauge c s x y := by
  unfold gauge
  rw [show -s*x+c*y=c*y-s*x by ring,show -s*y-c*x=-(c*x+s*y) by ring,
      abs_neg,max_comm]

theorem normalize_frame {c s : ℝ} (sq : c^2+s^2=1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, C t + S t = |c|+|s| ∧
      ∀ x y, gauge (C t) (S t) x y = gauge c s x y := by
  rcases le_total 0 c with hc|hc <;> rcases le_total 0 s with hs|hs
  · obtain ⟨t,ht,h1,h2⟩ := chart hc hs sq
    exact ⟨t,ht,by rw [h1,h2,abs_of_nonneg hc,abs_of_nonneg hs],by simp [h1,h2]⟩
  · obtain ⟨t,ht,h1,h2⟩ := chart (neg_nonneg.mpr hs) hc (by linarith only [sq])
    refine ⟨t,ht,by rw [h1,h2,abs_of_nonneg hc,abs_of_nonpos hs,add_comm],?_⟩
    intro x y
    rw [h1,h2,spin_gauge]
  · obtain ⟨t,ht,h1,h2⟩ := chart hs (neg_nonneg.mpr hc) (by linarith only [sq])
    refine ⟨t,ht,by rw [h1,h2,abs_of_nonpos hc,abs_of_nonneg hs,add_comm],?_⟩
    intro x y
    simpa only [h1,h2,neg_neg] using (spin_gauge s (-c) x y).symm
  · obtain ⟨t,ht,h1,h2⟩ := chart (neg_nonneg.mpr hc) (neg_nonneg.mpr hs)
      (by linarith only [sq])
    refine ⟨t,ht,by rw [h1,h2,abs_of_nonpos hc,abs_of_nonpos hs],?_⟩
    intro x y
    rw [h1,h2,spin_gauge (-s) c,spin_gauge]

structure Pose where
  x : ℝ
  y : ℝ
  t : ℝ

noncomputable def Pose.dist (p : Pose) (z : Point) :=
  gauge (C p.t) (S p.t) (z.1-p.x) (z.2-p.y)

def Pose.openSquare (p : Pose) := {z : Point | p.dist z < 1/2}

noncomputable def Pose.extent (p : Pose) := (C p.t + S p.t)/2

def Within (L w x : ℝ) := margin L + w ≤ x ∧ x ≤ margin L + L - w

structure Fits (L : ℝ) (p : Pose) : Prop where
  chart : p.t ∈ Set.Icc (0:ℝ) 1
  x : Within L p.extent p.x
  y : Within L p.extent p.y

structure Owns (L : ℝ) (p : Pose) (i : Mark) : Prop extends Fits L p where
  nearest : ∀ j : Mark, p.dist (mark i) ≤ p.dist (mark j)
  inside : p.dist (mark i) ≤ 499995/1000000

theorem Owns.open_mark {L : ℝ} {p : Pose} {i : Mark} (h : Owns L p i) :
    mark i ∈ p.openSquare :=
  h.inside.trans_lt (by norm_num : (499995:ℝ)/1000000 < 1/2)

theorem gauge_inside {p : Tile} (sq : p.c^2+p.s^2=1) (z : Point)
    (h : gauge p.c p.s (z.1-p.x) (z.2-p.y) < 1/2) : z ∈ interior p := by
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  refine ⟨2*(p.c*(z.1-p.x)+p.s*(z.2-p.y)), 2*(p.c*(z.2-p.y)-p.s*(z.1-p.x)),
    ?_,?_,Prod.ext ?_ ?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [a]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [b]
  · dsimp only [point]
    linear_combination (z.1-p.x)*sq
  · dsimp only [point]
    linear_combination (z.2-p.y)*sq

theorem corners_within {c s L x : ℝ}
    (h : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      x+(c*u+s*v)/2 ∈ Set.Icc (margin L) (margin L + L)) :
    Within L ((|c|+|s|)/2) x := by
  have a := h 1 1 (by norm_num) (by norm_num)
  have b := h (-1) 1 (by norm_num) (by norm_num)
  have d := h 1 (-1) (by norm_num) (by norm_num)
  have e := h (-1) (-1) (by norm_num) (by norm_num)
  simp only [Set.mem_Icc] at a b d e
  rcases le_total 0 c with hc|hc <;> rcases le_total 0 s with hs|hs <;>
    simp only [Within,abs_of_nonneg,abs_of_nonpos, hc, hs] <;> constructor <;> linarith

theorem pose_of_tile {L : ℝ} {p : Tile} (sq : p.c^2+p.s^2=1)
    (box : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      (point p u v).1 ∈ Set.Icc (margin L) (margin L + L) ∧
      (point p u v).2 ∈ Set.Icc (margin L) (margin L + L)) :
    ∃ q : Pose, Fits L q ∧ q.openSquare ⊆ interior p := by
  obtain ⟨t,ht,hs,hg⟩ := normalize_frame sq
  refine ⟨⟨p.x,p.y,t⟩, ⟨ht,?_,?_⟩,?_⟩
  · dsimp only [Pose.extent]
    rw [hs,← abs_neg p.s]
    apply corners_within
    intro u v hu hv
    simpa only [point,neg_mul,sub_eq_add_neg] using (box u v hu hv).1
  · dsimp only [Pose.extent]
    rw [hs,add_comm |p.c|]
    apply corners_within
    intro u v hu hv
    exact (box u v hu hv).2
  · intro z hz
    change gauge (C t) (S t) (z.1-p.x) (z.2-p.y) < 1/2 at hz
    rw [hg] at hz
    exact gauge_inside sq z hz

theorem scaled_wall {L x : ℝ} {p : Pose} (small : L ≤ U)
    (h : Within L p.extent x) : Rack.Between p.t (x*Rack.D) := by
  unfold Within margin U Pose.extent at h
  unfold U at small
  dsimp only [Rack.Between,Rack.reach,Rack.D,Rack.N]
  push_cast
  constructor <;> linarith

theorem Fits.has_owner {L : ℝ} {p : Pose} (fit : Fits L p) (small : L ≤ U) :
    ∃ i : Mark, Owns L p i := by
  obtain ⟨j,h1,h2⟩ := Rack.cover fit.chart (scaled_wall small fit.x) (scaled_wall small fit.y)
  have near : p.dist (mark j) ≤ 499995/1000000 := by
    unfold Pose.dist gauge mark
    simp only [u,v,Rack.radius,Rack.D] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    rw [max_le_iff,abs_le,abs_le]
    rw [abs_le] at h1 h2
    constructor <;> constructor <;> linarith only [h1,h2]
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun k => p.dist (mark k))
    (Finset.univ_nonempty : (Finset.univ : Finset Mark).Nonempty)
  exact ⟨i,fit,fun k => hi k (Finset.mem_univ _),(hi j (Finset.mem_univ _)).trans near⟩

end ConjectureLab.Pack18
