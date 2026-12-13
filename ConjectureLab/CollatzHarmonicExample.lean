module

public import ConjectureLab.CollatzHarmonicMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two routes to the same odd target

The longer path uses only gaps one and two. A path that
includes longer gaps reaches the very same odd integer with
the same odd count and saves one step. This excludes a binary
progression of starts from the finite row and all later rows.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

set_option maxRecDepth 4096 in
theorem slow_path : Path 36 20 15166603265 769544219 := by
  unfold Partners.Path
  decide +kernel

set_option maxRecDepth 4096 in
theorem fast_path : Path 35 20 7583301679 769544219 := by
  unfold Partners.Path
  decide +kernel

theorem doubled_weight : weight 20 7583301679 = 2*weight 20 15166603265 := by
  rw [path_weight fast_path,path_weight slow_path,gain,gain]
  norm_num

theorem binary_skip (p : Path (t+1) d x y) (q : Path t d z y) (r : ℕ) :
    Can d 1 (2^(t+1)*r+x) := by
  have a : Path (t+1) d (2^(t+1)*r+x) (3^d*r+y) := by
    unfold Partners.Path
    rw [orbit_shortcut_affine,oddSteps_affine,p.2,p.1]
    exact ⟨rfl,rfl⟩
  have b : Path t d (2^t*r+z) (3^d*r+y) := by
    unfold Partners.Path
    rw [orbit_shortcut_affine,oddSteps_affine,q.2,q.1]
    exact ⟨rfl,rfl⟩
  exact ⟨2^t*r+z,by
    rw [Frontier.image_of_path a,Frontier.image_of_path b,pow_succ' 2 t,pow_one,mul_assoc]⟩

theorem skipped (r : ℕ) (h : 20 ≤ d) : ¬ Active d (2^36*r+15166603265) := by
  rintro ⟨_,a⟩
  exact a.leader.fast ((binary_skip slow_path fast_path r).later h)

end
end OddMass
end ConjectureLab.Collatz
