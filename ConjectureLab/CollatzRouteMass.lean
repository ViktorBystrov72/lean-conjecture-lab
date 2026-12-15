module

public import ConjectureLab.CollatzRouteKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the two bounds on total mass
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

def Mass (b m : ℕ) (g : ℕ → ℝ) :=
  (∀ x ∈ active b m, 0 ≤ g x) ∧ (∑ x ∈ active b m, g x) ≤ 1

def Major (b m : ℕ) (θ : ℝ) (f : ℕ → ℝ) :=
  ∃ g, Mass b m g ∧ ∀ x ∈ active b m, f x ≤ (g x)^θ

def compressed (m x : ℕ) := 𝔼 w ∈ flips m, price^fee m x w

theorem compressed_pos (m x : ℕ) : 0 < compressed m x :=
  expect_pos (fun _ _ => pow_pos price_pos _) (has_flips _)

theorem compressed_mass (p : 128 ≤ m) (l : b ≤ m) : Mass b (2*m) (compressed m) := by
  refine ⟨fun x _ => (compressed_pos m x).le,?_⟩
  unfold compressed
  rw [← expect_sum_comm]
  exact expect_le (has_flips _) (fun _ hw => code_weight p l (mem_flips.mp hw))

variable {g f : ℕ → ℝ} {β θ η : ℝ}

theorem Mass.forward (h : Mass b m g) (l : b ≤ m) (K : Kernel) :
    Mass b (2*m) (K.transfer m g) :=
  ⟨fun _ hx => K.transfer_pos l h.1 hx,by rw [K.transfer_sum l]; exact h.2⟩

theorem sum_combined (p : Mass b m f) (q : Mass b m g) (hb : 0 ≤ β) (ht : 0 ≤ θ) :
    (∑ x ∈ active b m, (β*f x + θ*g x)) ≤ β+θ := by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_of_le_one_right hb p.2) (mul_le_of_le_one_right ht q.2)

def blend (β θ : ℝ) (f g : ℕ → ℝ) (x : ℕ) := (β*f x + θ*g x)/(β+θ)

theorem blend_mass (p : Mass b m f) (q : Mass b m g) (hb : 0 < β) (ht : 0 ≤ θ) :
    Mass b m (blend β θ f g) := by
  constructor
  · intro x hx
    have := p.1 x hx
    have := q.1 x hx
    unfold blend
    positivity
  unfold blend
  rw [← sum_div]
  exact (div_le_one (by positivity)).mpr (sum_combined p q hb.le ht)

theorem blend_positive (p : 0 < f x) (q : 0 ≤ g x) (hb : 0 < β) (ht : 0 ≤ θ) :
    0 < blend β θ f g x := by unfold blend; positivity

theorem blend_eq (hb : 0 < β) (ht : 0 ≤ θ) (e : β+θ=η) (f g : ℕ → ℝ) (x : ℕ) :
    β*f x + θ*g x = η * blend β θ f g x := by
  unfold blend
  rw [← e,mul_div_cancel₀ _ (by positivity)]

end
end ConjectureLab.Collatz.Route
