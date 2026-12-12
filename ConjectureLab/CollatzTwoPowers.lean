module

public import ConjectureLab.CollatzTwoShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covering the units by two ordered powers of two

Write M = 3^(h+1). Every unit modulo M³ is of the form
3·2^i + 2^j, with i < j < 19 M². Only two odd positions are used.
The two upper ternary blocks come from the linear and quadratic
terms of a binomial expansion.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {M c h x y w : ℕ}

theorem moments (hc : ¬3 ∣ c) (h z : ℕ) :
    ∃ x y, x ≤ y ∧ y < 27*3^(h+1) ∧
      2*first x y+3^(h+1)*(c*second x y) ≡
        z+3^(h+1)*(c*first x y) [MOD (3^(h+1))^2] := by
  let M := 3^(h+1)
  obtain ⟨u,v,l,le,b,p,e⟩ := seed h z
  have g : 2*first u v ≡ z+M*(c*first u v) [MOD M] :=
    e.trans (show z+M*(c*first u v) ≡ z [MOD M] from Nat.add_mul_mod_self_left _ _ _).symm
  obtain ⟨t,_,q⟩ := shift g (h+1)
  obtain ⟨x,y,m,r,d,f,a⟩ := move hc b l le p t
  refine ⟨x,y,r,d,?_⟩
  rw [sq]
  calc
    _ = 2*first u v+M*(2*m+c*second x y) := by rw [f]; unfold M; ring
    _ ≡ 2*first u v+M*t [MOD M*M] := (a.mul_left' M).add_left _
    _ ≡ z+M*(c*first u v) [MOD M*M] := q
    _ ≡ z+M*(c*first x y) [MOD M*M] := by
      have b' : first x y ≡ first u v [MOD M] := by
        rw [f]
        exact Nat.add_mul_mod_self_left _ _ _
      exact ((b'.symm.mul_left c).mul_left' M).add_left _

theorem weighted (M c x y : ℕ) :
    2*(3*(1+M*c)^x+2*(1+M*c)^y)+(M*c)^2*first x y ≡
      10+M*(c*(2*first x y+M*(c*second x y))) [MOD M^3] := by
  have a := ((second_order M c x).mul_left 3).add ((second_order M c y).mul_left 2)
  convert a using 1 <;> simp only [first,second] <;> ring

theorem power_lift (hc : ¬3 ∣ c) (h z : ℕ) :
    ∃ x y, x ≤ y ∧ y < 27*3^(h+1) ∧
      2*(3*(1+3^(h+1)*c)^x+2*(1+3^(h+1)*c)^y) ≡
        10+3^(h+1)*(c*z) [MOD (3^(h+1))^3] := by
  let M := 3^(h+1)
  obtain ⟨x,y,r,b,g⟩ := moments hc h z
  refine ⟨x,y,r,b,?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl ((M*c)^2*first x y))
  apply (weighted M c x y).trans
  have t := ((g.mul_left c).mul_left' M).add_left 10
  rw [show M*M^2=M^3 by ring] at t
  convert t using 1
  unfold M
  ring

/-- Ordered binary positions for an arbitrary unit. The length
bound is quadratic in M while the modulus is cubic in M. -/
theorem two_powers (h : ℕ) (u : ¬3 ∣ w) :
    ∃ i j, i < j ∧ j < 19*(3^(h+1))^2 ∧
      3*2^i+2^j ≡ w [MOD (3^(h+1))^3] := by
  let M := 3^(h+1)
  obtain ⟨c,hc,unit⟩ := unit_return h
  obtain ⟨b,l,e⟩ := visit h 0 (show ¬3 ∣ 5 by decide) u
  rw [zero_add] at e
  have e' : 2^b*10 ≡ 2*w [MOD M] := by
    rw [show 2^b*10=2*(2^b*5) by ring]
    exact e.mul_left 2
  obtain ⟨z,_,f⟩ := extend e' (scale_unit hc b) ((h+1)*2)
  rw [pow_mul 3] at f
  change 2^b*10+M*(2^b*c*z) ≡ 2*w [MOD M*M^2] at f
  rw [show M*M^2=M^3 by ring] at f
  obtain ⟨x,y,r,t,g⟩ := power_lift hc h z
  let P := period h
  refine ⟨b+P*x,b+P*y+1,?_,?_,?_⟩
  · have a := Nat.mul_le_mul_left P r
    omega
  · have le : 3*P = 2*M := by unfold P period M; rw [pow_succ]; ring
    have a := Nat.mul_le_mul_left P (show y+1 ≤ 27*M from t)
    have m : 0 < M^2 := by unfold M; positivity
    change b < P at l
    change b+P*y+1 < 19*M^2
    linarith only [l,a,congrArg (· * M) le,m]
  · apply Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime (M^3) 2 from ((show Nat.Coprime 3 2 by decide).pow_left _).pow_left _)
    rw [pow_succ 2,pow_add 2 b,pow_add 2 b,pow_mul 2,pow_mul 2,show P=period h by rfl,unit]
    have q := g.mul_left (2^b)
    refine Nat.ModEq.trans ?_ f
    convert q using 1 <;> ring

end
end Positions
end ConjectureLab.Collatz
