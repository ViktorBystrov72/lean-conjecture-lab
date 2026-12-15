module

public import ConjectureLab.CollatzRouteAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform lower bound for the mass of fast typical words
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

def quick (n : ℕ) := 199523*n/100000

def selected (n x : ℕ) :=
  univ.filter (fun w : Word n => n ≤ 2050*rare w ∧ Routing.price w x < quick n)

theorem atypical (w : Word n) (h : ¬n ≤ 2050*rare w) :
    159363*(n:ℝ)^2 ≤ 200000000000*excess w^2 := by
  have a : (2050:ℝ)*rare w < n := by exact_mod_cast (lt_of_not_ge h)
  have q : (n:ℝ) ≤ -1025*excess w := by unfold excess; linarith
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) q 2,sq_nonneg (excess w)]

theorem costs (x : ℕ) (w : Word n) :
    159363*(n:ℝ)^2 ≤ (79872*n)*(Routing.price w x:ℝ) + 160000*n +
      200000000000*excess w^2 + 159363*(n:ℝ)^2*(if w ∈ selected n x then 1 else 0) := by
  have p : 0 ≤ (n:ℝ) := by positivity
  have g : 0 ≤ (79872*n)*(Routing.price w x:ℝ) + 160000*n := by positivity
  split
  · linarith only [g,sq_nonneg (excess w)]
  next m =>
    rw [selected,mem_filter] at m
    by_cases a : n ≤ 2050*rare w
    · have f : quick n ≤ Routing.price w x :=
        le_of_not_gt (fun h => m ⟨mem_univ _,a,h⟩)
      have u : (199523:ℝ)*n ≤ 100000*(Routing.price w x:ℝ)+100000 := by
        exact_mod_cast (show 199523*n ≤ 100000*Routing.price w x+100000 by
          unfold quick at f; omega)
      linarith only [mul_le_mul_of_nonneg_left u p,sq_nonneg (n:ℝ),p,sq_nonneg (excess w)]
    linarith only [g,atypical w a]

theorem selected_mass :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x, 1/159363 ≤ ∑ w ∈ selected n x, mass w := by
  obtain ⟨C,h⟩ := mean_price
  obtain ⟨N,g⟩ := exists_nat_gt (C + 160000 + 200000000000*2047)
  filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_ge_atTop 1] with n l a
  intro x
  let f := fun w : Word n => if w ∈ selected n x then (1:ℝ) else 0
  have e : avg n f = ∑ w ∈ selected n x, mass w := by
    simp only [avg,f,mul_ite,mul_one,mul_zero,← sum_filter]
    simp
  have r := avg_mono (costs (n := n) x)
  rw [avg_const,avg_add,avg_add,avg_add,avg_mul,avg_const,avg_mul,variance,
    avg_mul _ f,e] at r
  have b : C+160000+200000000000*2047 ≤ (n:ℝ) :=
    g.le.trans (by exact_mod_cast l)
  have p : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  linarith only [r,mul_le_mul_of_nonneg_left (h n x) p.le,mul_le_mul_of_nonneg_left b p.le]

end
end ConjectureLab.Collatz.Route
