module

public import ConjectureLab.CollatzRouteArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonzero carry puts one endpoint outside the central arc
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

def location (n x : ℕ) : ℝ := (rep n x:ℝ)/27^n

theorem location_range (n x : ℕ) : location n x ∈ Set.Icc (-1/2) (1/2) := by
  obtain ⟨l,u⟩ := rep_bounds n x
  have l' : -(27:ℝ)^n ≤ 2*rep n x := by exact_mod_cast l
  have u' : 2*(rep n x:ℝ) < 27^n := by exact_mod_cast u
  rw [Set.mem_Icc,location,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem point_cube (n x : ℕ) : point n x ^ 3 = turn (location n x) := by
  rw [point,root,← pow_mul,← Complex.exp_nat_mul,turn,location,
    Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (rep_eq n x)
  have e : (x:ℂ) - rep n x = 27^n*k := by exact_mod_cast hk
  refine ⟨k,?_⟩
  push_cast
  rw [sub_eq_iff_eq_add.mp e]
  field_simp
  ring

theorem location_step (l : 0 < n) (x : ℕ) (a : Bool) :
    (2:ℝ)^span a*location (n-1) (parent n x a) =
      27*location n x + carry n x a := by
  have e : (2:ℝ)^span a*rep (n-1) (parent n x a) = rep n x + 27^(n-1)*carry n x a :=
    by exact_mod_cast carry_eq n x a
  have z : (27:ℝ)^n = 27*27^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel l]
  unfold location
  rw [z,← mul_div_assoc,← mul_div_assoc,e]
  field_simp

theorem carry_arc (p : 0 < n) (h : carry n x a ≠ 0) :
    location n x ∈ arc ∨ location (n-1) (parent n x a) ∈ arc := by
  by_contra! q
  have lt (m y : ℕ) (e : location m y ∉ arc) : |location m y| < 1/2^166 :=
    lt_of_not_ge (fun v => e ⟨location_range _ _,v⟩)
  have u := lt _ _ q.1
  have v := lt _ _ q.2
  have l : |(carry n x a:ℝ)| < 1 := by
    rw [show (carry n x a:ℝ) = 2^span a * location (n-1) (parent n x a) -
      27*location n x by rw [location_step p]; ring]
    apply (abs_sub _ _).trans_lt
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^span a),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 27)]
    cases a <;> norm_num [span] <;> linarith
  have : |carry n x a| < 1 := by exact_mod_cast l
  rw [abs_lt] at this
  omega

end
end ConjectureLab.Collatz.Route
