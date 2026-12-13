module

public import ConjectureLab.Pack18.Scene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport a whole scene, including its chosen nearest marks, by box isometries. -/
@[expose] public section
namespace ConjectureLab.Pack18
open Angle

inductive Mirror where
  | swap
  | flipX
  | flipY
  deriving DecidableEq

namespace Mirror

def perm (s : Mirror) (i : Mark) : Mark :=
  let table : List Mark := match s with
    | .swap => [7,12,2,17,4,15,9,0,19,6,10,14,1,20,11,5,16,3,18,8,13]
    | .flipX => [19,20,17,18,15,16,14,12,13,9,10,11,7,8,6,4,5,2,3,0,1]
    | .flipY => [1,0,3,2,5,4,6,8,7,11,10,9,13,12,14,16,15,18,17,20,19]
  table.getD i 0

noncomputable def pointMap (s : Mirror) (z : Point) : Point :=
  match s with
  | .swap => (z.2,z.1)
  | .flipX => (U-z.1,z.2)
  | .flipY => (z.1,U-z.2)

noncomputable def move (s : Mirror) (p : Pose) : Pose :=
  let z := s.pointMap (p.x,p.y)
  ⟨z.1,z.2,(1-p.t)/(1+p.t)⟩

theorem inv (s : Mirror) : ∀ i, s.perm (s.perm i) = i := by
  cases s <;> decide +kernel

theorem inj (s : Mirror) : Function.Injective s.perm :=
  Function.LeftInverse.injective (g := s.perm) s.inv

theorem inv_point (s : Mirror) (z : Point) : s.pointMap (s.pointMap z) = z := by
  cases s <;> simp [pointMap]

theorem map_mark (s : Mirror) (i : Mark) :
    mark (s.perm i) = s.pointMap (mark i) := by
  have total : (Rack.N:ℝ)/Rack.D = U := by norm_num [Rack.N,Rack.D,U]
  have refl {a b : Nat} (eq : a+b=Rack.N) : (a:ℝ)/Rack.D = U-(b:ℝ)/Rack.D := by
    rw [← total,← eq, Nat.cast_add, add_div, add_sub_cancel_right]
  cases s with
  | swap =>
    have hh : ∀ j : Mark, Rack.mx (swap.perm j) = Rack.my j ∧
        Rack.my (swap.perm j) = Rack.mx j := by decide +kernel
    simp only [mark,pointMap,(hh i).1,(hh i).2]
  | flipX =>
    have hh : ∀ j : Mark, Rack.mx (flipX.perm j)+Rack.mx j = Rack.N ∧
        Rack.my (flipX.perm j) = Rack.my j := by decide +kernel
    exact Prod.ext (refl (hh i).1) (by simp only [mark,pointMap,(hh i).2])
  | flipY =>
    have hh : ∀ j : Mark, Rack.mx (flipY.perm j) = Rack.mx j ∧
        Rack.my (flipY.perm j)+Rack.my j = Rack.N := by decide +kernel
    exact Prod.ext (by simp only [mark,pointMap,(hh i).1]) (refl (hh i).2)

theorem dist (s : Mirror) (p : Pose) (ht : p.t ∈ Set.Icc (0:ℝ) 1) (z : Point) :
    (s.move p).dist (s.pointMap z) = p.dist z := by
  obtain ⟨_,hc,hs⟩ := reflection ht
  cases s <;> simp only [Pose.dist,move,pointMap,hc,hs,gauge]
  · rw [add_comm (S p.t * _),← neg_sub (C p.t * (z.2-p.y)),abs_neg]
  · rw [show U-z.1-(U-p.x) = -(z.1-p.x) by ring]
    rw [show S p.t * -(z.1-p.x) + C p.t*(z.2-p.y) =
          C p.t*(z.2-p.y) - S p.t*(z.1-p.x) by ring]
    rw [show S p.t*(z.2-p.y)-C p.t * -(z.1-p.x) =
          C p.t*(z.1-p.x)+S p.t*(z.2-p.y) by ring,max_comm]
  · rw [show U-z.2-(U-p.y) = -(z.2-p.y) by ring]
    rw [show S p.t*(z.1-p.x)+C p.t * -(z.2-p.y) =
          -(C p.t*(z.2-p.y)-S p.t*(z.1-p.x)) by ring]
    rw [show S p.t * -(z.2-p.y)-C p.t*(z.1-p.x) =
          -(C p.t*(z.1-p.x)+S p.t*(z.2-p.y)) by ring,abs_neg,abs_neg,max_comm]

theorem fits {p : Pose} {L : ℝ} (s : Mirror) (h : Fits L p) : Fits L (s.move p) := by
  have ext : (s.move p).extent = p.extent := by
    obtain ⟨_,hc,hs⟩ := reflection h.chart
    simp only [move,Pose.extent,hc,hs]
    rw [add_comm]
  have rev {x : ℝ} (hx : Within L p.extent x) : Within L p.extent (U-x) := by
    unfold Within margin at *
    constructor <;> linarith only [hx]
  refine ⟨(reflection h.chart).1, ?_, ?_⟩
  · rw [ext]
    cases s
    · exact h.y
    · exact rev h.x
    · exact h.x
  · rw [ext]
    cases s
    · exact h.x
    · exact h.y
    · exact rev h.y

theorem owns {p : Pose} {i : Mark} {L : ℝ} (s : Mirror) (h : Owns L p i) :
    Owns L (s.move p) (s.perm i) := by
  refine ⟨s.fits h.toFits,?_,?_⟩
  · intro j
    rw [map_mark,dist s _ h.chart,← inv s j,map_mark s (s.perm j),dist s _ h.chart]
    exact h.nearest _
  · rw [map_mark,dist s _ h.chart]
    exact h.inside

theorem move_disjoint {p q : Pose} (s : Mirror)
    (hp : p.t ∈ Set.Icc (0:ℝ) 1) (hq : q.t ∈ Set.Icc (0:ℝ) 1)
    (h : Disjoint p.openSquare q.openSquare) :
    Disjoint (s.move p).openSquare (s.move q).openSquare := by
  apply Set.disjoint_left.mpr
  intro z
  rw [← s.inv_point z]
  simp only [Pose.openSquare,Set.mem_ofPred_eq,s.dist _ hp,s.dist _ hq]
  have key := Set.disjoint_left.mp h
  exact key (a := s.pointMap z)

noncomputable def reindex (s : Mirror) (p : Mark → Pose) (i : Mark) :=
  s.move (p (s.perm i))

theorem transport {L : ℝ} {holes : Finset Mark} {p : Mark → Pose}
    (s : Mirror) (h : Scene L holes p) :
    Scene L (holes.image s.perm) (s.reindex p) := by
  have old (i : Mark) (hi : i ∉ holes.image s.perm) : s.perm i ∉ holes :=
    fun bad => hi (Finset.mem_image.mpr ⟨s.perm i,bad,s.inv i⟩)
  constructor
  · intro i hi
    simpa only [reindex,inv] using s.owns (h.valid _ (old i hi))
  · intro i hi j hj ne
    have a := old i hi
    have b := old j hj
    exact s.move_disjoint (h.valid _ a).chart (h.valid _ b).chart
      (h.disjoint _ a _ b (s.inj.ne ne))

end Mirror

def labels (g : List Mirror) := fun i : Mark => g.foldl (fun j s => s.perm j) i

noncomputable def moved (g : List Mirror) (p : Mark → Pose) :=
  g.foldl (fun q s => s.reindex q) p

theorem Scene.transport {L : ℝ} {holes : Finset Mark} {p : Mark → Pose}
    (g : List Mirror) (h : Scene L holes p) :
    Scene L (holes.image (labels g)) (moved g p) := by
  induction g generalizing p holes with
  | nil =>
    rw [show labels [] = id from rfl,Finset.image_id]
    exact h
  | cons s g ih =>
    have hh := ih (s.transport h)
    rw [Finset.image_image] at hh
    exact hh

end ConjectureLab.Pack18
