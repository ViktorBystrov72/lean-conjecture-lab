import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Alternating vertical and horizontal increments

`chain` controls the accumulated error independently of the number
of steps. A list of increments records the two step lengths and
the changes of the second error on the two steps.
-/

namespace OrourkeSofa.Staircase

structure Step where
  rise : ℝ
  runBack : ℝ
  vertical : ℝ
  horizontal : ℝ

theorem chain (c e : ℝ) (s : List Step)
    (vert : ∀ a ∈ s, c*a.rise+a.vertical ≤ 0)
    (hor : ∀ a ∈ s, a.horizontal ≤ e*a.runBack) :
    c*(s.map Step.rise).sum +
      (s.map (fun a => a.vertical+a.horizontal)).sum ≤ e*(s.map Step.runBack).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have tail := ih (fun b hb => vert b (List.mem_cons_of_mem a hb))
      (fun b hb => hor b (List.mem_cons_of_mem a hb))
    have h₁ := vert a List.mem_cons_self
    have h₂ := hor a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    linarith only [tail,h₁,h₂]

theorem vertical (f₀ f₁ u₀ u₁ v₀ v₁ c e d : ℝ)
    (slope : c*d ≤ f₁-f₀) (transverse : -(e*d) ≤ u₁-u₀)
    (lo : 0 ≤ f₀+u₀+v₀) (hi : f₁+u₁+v₁ < 0) :
    (c-e)*d+(v₁-v₀) ≤ 0 := by linarith only [slope,transverse,lo,hi]

theorem obstruction (D R c e a v : ℝ)
    (estimate : c*D+v ≤ e*R) (endpoints : -2*a ≤ v)
    (small : 2*a+e*R < c*D) : False := by linarith only [estimate,endpoints,small]

theorem curveValue (x t a b C X Y : ℝ) :
    (C+(x-a)*X+(t-b)*Y-x^2/2) - (C-a^2/2) - (t-b)*Y =
      (x-a)*(X-a)-(x-a)^2/2 := by ring

theorem crossTerm (x z t p q k L : ℝ)
    (hp : p=k) (hq : q = -k-L*z*t) :
    -L*x*t-p-q=L*t*(z-x) := by
  rw [hp, hq]
  ring

theorem flat (a x b k q h L u : ℝ)
    (derivative : u*k+(h-b)*a+q*u+L*(h^2-b^2)/2+L*x*h*u=0)
    (paired : q= -k-L*x*h) (off : h ≠ b) :
    a= -L*(h+b)/2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr off)
  linear_combination derivative - u*paired

#print axioms chain
#print axioms vertical
#print axioms obstruction
#print axioms curveValue
#print axioms crossTerm
#print axioms flat

end OrourkeSofa.Staircase
