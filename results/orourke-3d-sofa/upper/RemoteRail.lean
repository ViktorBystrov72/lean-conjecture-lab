import RemoteWing

/-!
# A five-piece motion up to the diagonal

The transported diameter has vertical component -p and horizontal
length L. The unit of transverse depth has length sqrt 2, vertical
component q and horizontal coordinates (u,-d) before yaw.
-/

namespace OrourkeSofa.Remote.Rail

open Set Wing
noncomputable section

def route (t p q : ℝ) : Prop :=
  (t ∈ Icc (0:ℝ) (2/9) ∧ p = 0 ∧ q = 1) ∨
  (t = 2/9 ∧ p ∈ Icc (0:ℝ) 1 ∧ q = 1-11/16*p) ∨
  (t ∈ Icc (2/9:ℝ) (4/5) ∧ p = 1 ∧ q = 5/16) ∨
  (t = 4/5 ∧ p = 1 ∧ q ∈ Icc (0:ℝ) (5/16)) ∨
  (t ∈ Icc (4/5:ℝ) 1 ∧ p = 1 ∧ q = 0)

def run (p : ℝ) := Real.sqrt (33-p^2)
def offset (p q : ℝ) := p*q/run p
def depth (p q : ℝ) := Real.sqrt (2-q^2-offset p q ^ 2)
def scale (t : ℝ) := Real.sqrt (1+t^2)
def left (L u : ℝ) := 5/16*L+u
def right (L u : ℝ) := 5/16*L-u

variable {t p q L u d s : ℝ}

structure Data (t p q L u d s : ℝ) : Prop where
  yaw : 0 ≤ t
  stop : t ≤ 1
  up : 0 ≤ p
  cap : p ≤ 1
  roll : 0 ≤ q
  slab : q+11/16*p ≤ 1
  length : L^2+p^2 = 33
  long : 5656/1000 ≤ L
  short : L ≤ 5745/1000
  shift : L*u = p*q
  pos : 0 ≤ u
  small : u ≤ 18/100
  transv : d^2+q^2+u^2 = 2
  low : 1 ≤ d
  high : d ≤ 142/100
  norm : s^2 = 1+t^2
  one : 1 ≤ s

theorem ranges (h : route t p q) :
    t ∈ Icc (0:ℝ) 1 ∧ p ∈ Icc (0:ℝ) 1 ∧ 0 ≤ q ∧ q+11/16*p ≤ 1 := by
  rcases h with ⟨⟨a,b⟩,rfl,rfl⟩|⟨rfl,⟨a,b⟩,rfl⟩|⟨⟨a,b⟩,rfl,rfl⟩|
    ⟨rfl,rfl,⟨a,b⟩⟩|⟨⟨a,b⟩,rfl,rfl⟩ <;> exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem data (h : route t p q) :
    Data t p q (run p) (offset p q) (depth p q) (scale t) := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,i,j⟩ := ranges h
  have kp : p^2 ≤ 1 := by nlinarith
  have k : run p ^ 2 = 33-p^2 := Real.sq_sqrt (by linarith)
  have l : 5656/1000 ≤ run p := by nlinarith [show 0 ≤ run p from Real.sqrt_nonneg _]
  have m : run p ≤ 5745/1000 := by nlinarith [sq_nonneg p]
  have pos : 0 < run p := by linarith
  have f : run p * offset p q = p*q := mul_div_cancel₀ _ pos.ne'
  have g : 0 ≤ offset p q := div_nonneg (mul_nonneg c i) pos.le
  have s : offset p q ≤ 18/100*p := by
    apply le_of_mul_le_mul_left _ pos
    rw [f]
    nlinarith
  have v : offset p q ≤ 18/100 := by linarith
  have w : q^2+offset p q ^ 2 ≤ 1 := by nlinarith
  have y : depth p q ^ 2 = 2-q^2-offset p q ^ 2 := Real.sq_sqrt (by linarith)
  have z : 0 ≤ depth p q := Real.sqrt_nonneg _
  have r : scale t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)
  exact ⟨a,b,c,e,i,j,by linarith,l,m,f,g,v,by linarith,by nlinarith,
    by nlinarith [sq_nonneg q,sq_nonneg (offset p q)],r,
    by nlinarith [show 0 ≤ scale t from Real.sqrt_nonneg _,sq_nonneg t]⟩

theorem inclined (g : Data t 1 q L u d s) :
    L ≤ 566/100 ∧ 1377/1000 ≤ d ∧ d ≤ left L u*(4/5) := by
  have k := g.length
  have v := g.long
  have w := g.roll
  have x := g.slab
  have b : u ≤ 56/1000 := by nlinarith only [v,g.shift,x,g.pos]
  have l : 1377/1000 ≤ d := by
    nlinarith only [g.transv,g.low,g.pos,w,x,b,
      mul_nonneg (sub_nonneg.mpr (show q ≤ 5/16 by linarith)) (show 0 ≤ q+5/16 by linarith),
      mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ u+56/1000 by linarith [g.pos])]
  have m : d ≤ L/4 := by nlinarith [g.transv,sq_nonneg q,sq_nonneg u]
  exact ⟨by nlinarith,l,by unfold left; linarith [g.pos]⟩

theorem compare (h : route t p q) (g : Data t p q L u d s) :
    Gates t s L (left L u) (right L u) d := by
  have a := g.long
  have b := g.short
  have c := g.pos
  have e := g.small
  have pos : 0 < s := by linarith [g.one]
  have z : 0 ≤ L := by linarith
  have w : 0 < right L u := by unfold right; linarith
  have i : L-left L u ≤ 79/20 := by unfold left; linarith
  have j : right L u ≤ 9/5 := by unfold right; linarith
  have k : left L u ≤ 2 := by unfold left; linarith
  have base : 176/100 ≤ left L u := by unfold left; linarith
  have up (qe : 5/16 ≤ q) : d ≤ 138/100 := by nlinarith [g.transv,sq_nonneg u]
  rcases h with ⟨⟨x,y⟩,rfl,rfl⟩|⟨rfl,⟨x,y⟩,rfl⟩|⟨⟨x,y⟩,rfl,rfl⟩|
    ⟨rfl,rfl,_⟩|⟨⟨x,y⟩,rfl,rfl⟩
  · have l : 177/100 ≤ left L u := by unfold left; nlinarith [g.length]
    have o : u = 0 := by nlinarith [g.shift]
    rw [show d = 1 by nlinarith [g.low,g.transv]]
    exact start x y pos g.norm z l (by unfold left; linarith) w j i
  · have l : 177/100 ≤ left L u := by
      by_cases v : p ≤ 1/2
      · unfold left; nlinarith [g.length]
      have o : 1/100 ≤ u := by nlinarith [g.shift]
      unfold left; linarith
    apply Wing.change rfl pos g.norm z l k w j i g.low (up (by linarith))
    intro tall
    have m : 1-11/16*p ≤ 4/5 := by nlinarith [g.transv,sq_nonneg u]
    have n : 29/100 ≤ p := by linarith
    have r : 23/100 ≤ p*(1-11/16*p) := by nlinarith
    have off : 4/100 ≤ u := by nlinarith [g.shift]
    exact ⟨by unfold right; linarith,by unfold left; linarith⟩
  · obtain ⟨m,n,_⟩ := inclined g
    have off : 55/1000 ≤ u := by nlinarith [g.shift]
    exact Wing.middle x y pos g.norm z m (by unfold left; linarith) base w
      (by unfold right; linarith) n (up le_rfl)
  · obtain ⟨m,n,o⟩ := inclined g
    exact end_face le_rfl g.stop pos g.norm z m (by linarith) o w
      (by unfold right; linarith) n (Or.inl rfl)
  · obtain ⟨m,n,o⟩ := inclined g
    have off : u = 0 := by nlinarith [g.shift]
    have ds : d^2 = 2 := by linarith [g.transv,congrArg (fun v : ℝ => v^2) off]
    have ls : L = 4*d := by nlinarith [g.length,sq_nonneg (L-4*d)]
    exact end_face x y pos g.norm z m (by linarith) o w
      (by unfold right; linarith) n (Or.inr ⟨ls,ds⟩)

#print axioms ranges
#print axioms data
#print axioms inclined
#print axioms compare

end
end OrourkeSofa.Remote.Rail
