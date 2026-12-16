import RemoteSnapshot
import RemoteOctants

/-!
# Line sections of a sample row

A signed lattice step can be chosen before visiting any sites.
In that direction both inner wall disjunctions give one-sided cuts.
-/

namespace OrourkeSofa.Remote.LineSections

open Set Matrix Padded Snapshot
noncomputable section

def line (x y z u v w t : ℝ) : P := ![x+u*t,y-v*t,z+w*t]

variable {x y z u v w L H t : ℝ}

theorem line_x : line x y z u v w t 0 = x+u*t := rfl
theorem line_y : line x y z u v w t 1 = y-v*t := rfl
theorem line_z : line x y z u v w t 2 = z+w*t := rfl

theorem rising_lower (hu : 0 < u) : L ≤ x+u*t ↔ (L-x)/u ≤ t := by
  rw [div_le_iff₀ hu]
  constructor <;> intro <;> linarith

theorem rising_upper (hu : 0 < u) : x+u*t ≤ H ↔ t ≤ (H-x)/u := by
  rw [le_div_iff₀ hu]
  constructor <;> intro <;> linarith

theorem falling_lower (hv : 0 < v) : L ≤ y-v*t ↔ t ≤ (y-L)/v := by
  rw [le_div_iff₀ hv]
  constructor <;> intro <;> linarith

theorem falling_upper (hv : 0 < v) : y-v*t ≤ H ↔ (y-H)/v ≤ t := by
  rw [div_le_iff₀ hv]
  constructor <;> intro <;> linarith

def low (M e y z v w : ℝ) := max ((y-(M+2+e))/v) ((-e-z)/w)
def high (e x y u v : ℝ) := min ((1+e-x)/u) ((y-(-e))/v)

variable (M e x y z : ℝ) {u v w : ℝ}

theorem middle (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ) :
    room M e (line x y z u v w t) ↔
    max (low M e y z v w) (min ((-e-x)/u) ((y-(1+e))/v)) ≤ t ∧
      t ≤ min (high e x y u v) (max ((y-(M+1-e))/v) ((1+e-z)/w)) := by
  simp only [room,line_x,line_y,line_z,
    rising_upper hu,rising_lower hu,falling_upper hv,falling_lower hv,
    rising_lower hw,rising_upper hw,low,high,max_le_iff,le_min_iff,min_le_iff,le_max_iff]
  constructor
  · rintro ⟨a,b,c,d,f,g⟩
    exact ⟨⟨⟨c,d⟩,f⟩,⟨a,b⟩,g⟩
  · rintro ⟨⟨⟨c,d⟩,f⟩,⟨a,b⟩,g⟩
    exact ⟨a,b,c,d,f,g⟩

theorem first (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ) :
    room M e (line x y z u v w t) ∧ Snapshot.entry e (line x y z u v w t) ↔
    max (low M e y z v w) ((y-(1+e))/v) ≤ t ∧
      t ≤ min (high e x y u v) (min ((1+e-z)/w) ((e-x)/u)) := by
  simp only [room,Snapshot.entry,start,line_x,line_y,line_z,
    rising_upper hu,rising_lower hu,falling_upper hv,falling_lower hv,
    rising_lower hw,rising_upper hw,low,high,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨a,b,c,d,_,_⟩,u,_,_,f,_,g⟩
    exact ⟨⟨⟨c,d⟩,f⟩,⟨a,b⟩,g,u⟩
  · rintro ⟨⟨⟨c,d⟩,f⟩,⟨a,b⟩,g,u⟩
    exact ⟨⟨a,b,c,d,Or.inr f,Or.inr g⟩,u,a,b,f,d,g⟩

theorem last (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ) :
    room M e (line x y z u v w t) ∧ finish M e (line x y z u v w t) ↔
    max (low M e y z v w) ((-e-x)/u) ≤ t ∧
      t ≤ min (high e x y u v) ((y-(M+1-e))/v) := by
  simp only [room,finish,line_x,line_y,line_z,
    rising_upper hu,rising_lower hu,falling_upper hv,falling_lower hv,
    rising_lower hw,rising_upper hw,low,high,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨a,b,c,d,_,_⟩,f,_,g,_,_⟩
    exact ⟨⟨⟨c,d⟩,f⟩,⟨a,b⟩,g⟩
  · rintro ⟨⟨⟨c,d⟩,f⟩,⟨a,b⟩,g⟩
    exact ⟨⟨a,b,c,d,Or.inl f,Or.inl g⟩,f,a,g,c,d⟩

theorem integer (L H : ℝ) (t : ℤ) :
    L ≤ (t:ℝ) ∧ (t:ℝ) ≤ H ↔ ⌈L⌉ ≤ t ∧ t ≤ ⌊H⌋ := by
  rw [Int.ceil_le,Int.le_floor]

theorem rotated {A : Mat} (h : A ∈ SO) :
    ∃ k : P, Octants.direction k ∧ ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      ∀ (p b : P) (t : ℝ), A *ᵥ (p+(2*t) • k) + b =
        line ((A *ᵥ p+b) 0) ((A *ᵥ p+b) 1) ((A *ᵥ p+b) 2) u v w t := by
  obtain ⟨k,a,x,y,z⟩ := Octants.choose h
  refine ⟨k,a,2*(A *ᵥ k) 0,-2*(A *ᵥ k) 1,2*(A *ᵥ k) 2,
    by linarith, by linarith, by linarith,?_⟩
  intro p b t
  rw [mulVec_add,mulVec_smul]
  ext i
  fin_cases i <;> simp [line] <;> ring

#print axioms line_x
#print axioms line_y
#print axioms line_z
#print axioms rising_lower
#print axioms rising_upper
#print axioms falling_lower
#print axioms falling_upper
#print axioms middle
#print axioms first
#print axioms last
#print axioms integer
#print axioms rotated

end
end OrourkeSofa.Remote.LineSections
