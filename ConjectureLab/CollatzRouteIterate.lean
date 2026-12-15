module

public import ConjectureLab.CollatzRouteMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A doubling of the ternary precision contracts the exponent deficit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

theorem ancestor_slice (l : b ≤ m) (h : x ∈ active b (2*m)) (hw : w ∈ flips m) :
    ancestor (2*m) x w ∈ active b m := by
  have q := mem_flips.mp hw
  have e := ancestor_active (w := w) (by omega) h
  rw [show 2*m-w.length = m by omega] at e
  exact e

namespace Kernel
variable (K : Kernel) (a : Rates) {ρ θ : ℝ} {f : ℕ → ℝ}

def evolve (n k : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  𝔼 w ∈ flips k, K.path n x w * a.r^hits n x w * f (ancestor n x w)

theorem improve (p : 128 ≤ m) (l : b ≤ m) (h : Major b m θ f) (ht : 0 ≤ θ)
    (hp : 0 < ρ) (e : ρ*a.factor + θ = 1) :
    Major b (2*m) (1-ρ) (K.evolve a (2*m) m f) := by
  obtain ⟨g,hg,c⟩ := h
  let α := ρ*a.μ
  let β := α*a.c
  have ha : 0 < α := mul_pos hp a.μpos
  have hb : 0 < β := mul_pos ha a.cpos
  have hw : α + (1-ρ) ≤ 1 := by
    have u : α ≤ ρ := mul_le_of_le_one_right hp.le a.μle
    linarith
  have he : β+θ = 1-ρ := by
    unfold β α
    unfold Rates.factor at e
    linarith
  have tr := hg.forward l K
  refine ⟨_,blend_mass (compressed_mass p l) tr hb ht,?_⟩
  intro x hx
  have u := blend_positive (compressed_pos m x) (tr.1 _ hx) hb ht
  let X := payment (m/2) (2*m) x a.z
  let Y := fun w => price^fee m x w
  let Z := fun w => K.path (2*m) x w * g (ancestor (2*m) x w)
  have px : ∀ w ∈ flips m, 0 ≤ X w := by
    intro w _
    exact mul_nonneg (pow_nonneg gain_pos.le _) (pow_nonneg a.tiny.1 _)
  have py : ∀ w ∈ flips m, 0 ≤ Y w := fun _ _ => pow_nonneg price_pos.le _
  have pz : ∀ w ∈ flips m, 0 ≤ Z w := fun w hw =>
    mul_nonneg (K.bounds _ _ _).1 (hg.1 _ (ancestor_slice l hx hw))
  unfold evolve
  apply interpolation (has_flips m) ha.le hb.le ht he hw px py pz u
    (reverse a.tiny (full_slice p l) hx) (blend_eq hb ht he (compressed m) (K.transfer m g) x)
  intro w h
  have z := ancestor_slice l hx h
  exact a.intermediate (fee m x w) (hits (2*m) x w) (K.bounds _ _ _).1 (K.bounds _ _ _).2
    (hg.1 _ z) (c _ z) (by linarith) (by linarith)

end Kernel

end
end ConjectureLab.Collatz.Route
