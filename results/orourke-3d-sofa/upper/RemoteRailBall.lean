import RemoteRailWalls

/-!
# Extra material at the two ends of the bent bar

Each short attachment of station increment e tolerates a perturbation
of Euclidean radius e. The end of each carries a closed ball.
-/

namespace OrourkeSofa.Remote.RailBall

open Set Rail Wing RailWalls
noncomputable section

def nearEnd (e : ℝ) := 5/64+e
def cap (a e : ℝ) : Prop := e ∈ Icc (0:ℝ) (1/16) ∧
  (a = nearEnd e ∨ a = 1-nearEnd e)

variable {t p q L u d s a e : ℝ}

theorem z_span (h : route t p q) (g : Data t p q L u d s) (i : cap a e) :
    e ≤ Z p q a (1/4) ∧ Z p q a (1/4) ≤ 1-e := by
  have v : 1 ≤ p+q := by
    have r := g.roll
    rcases h with ⟨_,rfl,rfl⟩|⟨_,⟨x,_⟩,rfl⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> linarith
  obtain ⟨⟨a₀,a₁⟩,w⟩ := i
  have b : nearEnd e ≤ a ∧ a ≤ 1-nearEnd e := by
    unfold nearEnd at *
    rcases w with rfl|rfl <;> constructor <;> linarith
  obtain ⟨lo,hi⟩ := b
  unfold nearEnd at lo hi
  have z := g.up
  have r := g.cap
  have m := g.slab
  unfold Z
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hi z, v,g.roll,z,a₁,mul_nonneg a₀ z]
  · have j := mul_le_mul_of_nonneg_left r (show 0 ≤ 3/4-e by linarith)
    linarith only [mul_le_mul_of_nonneg_right lo z,j,m]

theorem floor (g : Data t p q L u d s) (pass : Gates t s L (left L u) (right L u) d)
    (he : e ∈ Icc (0:ℝ) (1/16)) :
    e*s ≤ Y t L u d (nearEnd e) (1/4) ∧
    Y t L u d (nearEnd e) (1/4) ≤ (1-e)*s := by
  let f := floorGap t (left L u) d
  let b := left L u*t-d
  have f₀ : 0 ≤ f := le_max_left _ _
  have f₁ : f ≤ s := pass.1
  have f₂ : 0 ≤ f+b := by
    unfold f b floorGap
    linarith only [le_max_right 0 (d-left L u*t)]
  have lt : 176/100 ≤ left L u ∧ left L u ≤ 2 := by
    unfold left; constructor <;> linarith [g.long,g.short,g.pos,g.small]
  have ht := g.yaw
  have ht₁ := g.stop
  have z := g.one
  have r := (RailWalls.along g).2.2.1
  have ea := he.1
  have eb := he.2
  have y : Y t L u d (nearEnd e) (1/4) = f+b/4+e*(L*t) := by
    unfold Y nearEnd f b left
    ring
  rw [y]
  have o : 0 ≤ L*t := mul_nonneg (by linarith [g.long]) ht
  have p : L*t ≤ 5745/1000*t := mul_le_mul_of_nonneg_right g.short ht
  have n := mul_le_mul_of_nonneg_right eb o
  have u₁ := mul_le_mul_of_nonneg_right eb (show 0 ≤ s by linarith)
  constructor
  · rcases le_total t (2/5) with j|j
    · have w : b ≤ -1/5 := by unfold b; nlinarith [lt.2,g.low]
      linarith only [r,u₁,w,f₂,mul_nonneg ea o]
    · have w : s ≤ L*t := by nlinarith [g.long]
      linarith only [mul_le_mul_of_nonneg_left w ea,f₂,f₀]
  · rcases le_total (d-left L u*t) 0 with j|j
    · have m : f = 0 := max_eq_left j
      have k : b ≤ 1 := (RailWalls.along g).2.1
      linarith only [k,m,n,p,u₁,z,ht₁]
    · have m : f = -b := by unfold f floorGap b; rw [max_eq_right j]; ring
      rcases le_total t (2/5) with k|k
      · linarith only [m,f₁,n,p,u₁,z,k]
      · have l : b ≥ 176/100*t-142/100 := by
          unfold b; nlinarith [lt.1,g.high]
        linarith only [l,m,n,p,u₁,z,k]

theorem guarded (h : route t p q) (g : Data t p q L u d s) (i : cap a e) :
    fits s (X t L u d a (1/4)) (Y t L u d a (1/4)) (Z p q a (1/4)) e := by
  obtain ⟨v,w⟩ := z_span h g i
  have pass := Rail.compare h g
  obtain ⟨m,n⟩ := floor g pass i.1
  obtain ⟨⟨ea,eb⟩,side⟩ := i
  have ht := g.yaw
  have ht₁ := g.stop
  have z := g.one
  have es := mul_le_mul_of_nonneg_right eb (show 0 ≤ s by linarith)
  have el := mul_le_mul_of_nonneg_right eb (show 0 ≤ L by linarith [g.long])
  have den := (RailWalls.along g).1
  have o := (RailWalls.along g).2.2.2.1
  have b : nearEnd e ≤ a ∧ a ≤ 1-nearEnd e := by
    unfold nearEnd at *
    rcases side with rfl|rfl <;> constructor <;> linarith
  obtain ⟨lo,hi⟩ := b
  have l : 0 ≤ L := by linarith [g.long]
  have k : 0 ≤ a := by unfold nearEnd at lo; linarith
  have k₁ : a ≤ 1 := by unfold nearEnd at hi; linarith
  refine ⟨?_,?_,?_,?_,v,w,?_⟩
  · have x := mul_le_mul_of_nonneg_right hi l
    have j := mul_le_mul_of_nonneg_left
      (show s ≤ L by linarith [g.long,(RailWalls.along g).2.2.1]) ea
    unfold nearEnd at x
    unfold right at den
    unfold X
    linarith only [den,j,x]
  · unfold X
    linarith only [mul_nonneg k l,g.short,o,g.pos,z,es]
  · unfold Y at m ⊢
    linarith only [m,mul_le_mul_of_nonneg_right lo (mul_nonneg l ht)]
  · have j : t*L ≤ 5745/1000 := by nlinarith [g.short]
    unfold Y
    linarith only [pass.1,j,mul_le_mul_of_nonneg_right k₁ (mul_nonneg ht l),
      mul_le_mul_of_nonneg_right g.small ht,ht₁,g.low,z,es]
  · rcases side with rfl|rfl
    · exact Or.inr n
    · left
      unfold X nearEnd
      linarith only [z,es,o,el,g.pos,g.short]

#print axioms z_span
#print axioms floor
#print axioms guarded

end
end OrourkeSofa.Remote.RailBall
