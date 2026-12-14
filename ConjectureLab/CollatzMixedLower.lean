module

public import ConjectureLab.CollatzMixedProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A matching positive contribution at every fixed separation

Lift a cheapest path to all higher ternary digits. Its start
runs through the whole shorter period in permuted order. Every
unit lift accepts an optimal prefix at the additional depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def supported (d z : ℕ) := if 3 ∣ z then (0:ℝ) else best z d

theorem supported_sum (d : ℕ) :
    ∑ z ∈ range (3^d), supported d z = ∑ z ∈ units d, best z d := by
  rw [units,sum_filter]
  apply sum_congr rfl
  intro z _
  simp only [supported,ite_not]

theorem from_lift (pi : 0 < i) (pd : 0 < d) (a : y ∈ units i) (x : ℕ)
    (p : Partners.Path (cost i y) i x y) (q : ℕ) :
    best y i ^ 2 * supported d ((x+2^(cost i y)*q)%3^d) ≤
      best (3^i*q+y) i * best (3^i*q+y) (d+i) := by
  have u := (mem_filter.mp a).2
  have path : Partners.Path (cost i y) i (x+2^(cost i y)*q) (3^i*q+y) := by
    rw [Partners.Path,add_comm x,oddSteps_affine,orbit_shortcut_affine,p.1,p.2]
    exact ⟨rfl,rfl⟩
  have v : ¬3 ∣ 3^i*q+y := path.1 ▸ unit_target (pi.trans_eq path.2.symm)
  rw [same_depth le_rfl v u (show 3^i*q+y ≡ y [MOD 3^i] from Nat.mul_add_mod _ _ _)]
  unfold supported
  split
  · rw [mul_zero]
    exact mul_nonneg (best_pos _ _).le (best_pos _ _).le
  · rename_i h
    have b : ¬3 ∣ x+2^(cost i y)*q :=
      fun e => h (((Nat.mod_modEq _ (3^d)).dvd_iff (dvd_pow_self 3 pd.ne')).mpr e)
    rw [reduce_best pd b,pow_two,mul_assoc,mul_comm (best y i) (best _ d)]
    exact mul_le_mul_of_nonneg_left (transport b path d) (best_pos _ _).le

theorem row_lower (pi : 0 < i) (pd : 0 < d) (a : y ∈ units i) :
    best y i ^ 2 * (∑ z ∈ units d, best z d) ≤
      ∑ q ∈ range (3^d), best (3^i*q+y) i * best (3^i*q+y) (d+i) := by
  obtain ⟨x,p⟩ := cost_spec i (mem_filter.mp a).2
  have h := Routing.permute d _ x (Routing.pow32 d (cost i y))
  have inj := card_image_iff.mp (congrArg Finset.card h)
  rw [← supported_sum,← h,sum_image inj,mul_sum,h]
  exact sum_le_sum fun q _ => from_lift pi pd a x p q

theorem pair_lower (pi : 0 < i) (pd : 0 < d) : square i * mean d ≤ pair i d := by
  have h := sum_le_sum (s := units i) fun y a => row_lower pi pd a
  rw [← sum_mul] at h
  rw [pair,expect,block_sum pi,square,mean,avg,div_mul_div_comm,pow_add,mul_comm ((3:ℝ)^i)]
  exact div_le_div_of_nonneg_right h (by positivity)

end
end MixedSlopes
end ConjectureLab.Collatz
