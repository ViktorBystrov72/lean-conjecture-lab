module

public import ConjectureLab.CollatzDigitConcentration
import Mathlib.Tactic.Linarith

/-!
# Lists of proposed dates that may depend on the size of the input
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real
open scoped Classical
noncomputable section

variable {σ : Type*} {h N R : ℕ} {A : ℕ → Test}

/-- A local list may be changed at every scale. It need only cover
all the answers which count as a hit in that multiplicative interval. -/
def Palette (A : ℕ → Test) (f : ℕ → ℕ → σ) (R : ℕ) : Prop :=
  ∀ a : ℕ, ∃ F : Finset σ, F.card ≤ R ∧ ∀ y t d,
    a ≤ y → y < 3*(a+2) → A y t d → f t d ∈ F

theorem Palette.width {f : ℕ → ℕ → σ} (w : Palette A f R)
    (g : ∀ t d : ℕ, Function.Injective fun p => f (t+p) (d+odds p)) : Width A R := by
  intro a t d
  obtain ⟨F,b,e⟩ := w a
  let u := fun p => f (t+p) (d+odds p)
  have v : Function.LeftInverse (Function.invFun u) u := Function.leftInverse_invFun (g t d)
  refine ⟨F.image (Function.invFun u),card_image_le.trans b,?_⟩
  intro y p l r q
  exact mem_image.mpr ⟨u p,e y _ _ l r q,v p⟩

theorem list_bound (x : 2^h ≤ N) (w : Palette A (fun t d => t+d) R) :
    √((h:ℝ)+1)*(accepted A N).card ≤ 12*(R:ℝ)*2^201*N := by
  apply concentration x
  apply w.width
  intro t d p q e
  change t+p+(d+odds p) = t+q+(d+odds q) at e
  rcases le_total p q with a | a <;> have := odds_mono a <;> omega

/-- If there are R possible answers in each band of the form
[B,6B], the zero-based source window is covered by that band. -/
theorem list_by_size (x : 2^h ≤ N) (D : ℕ → Finset ℕ)
    (l : ∀ B : ℕ, 0 < B → ∃ F : Finset ℕ, F.card ≤ R ∧ ∀ z,
      B ≤ z → z ≤ 6*B → D z ⊆ F) :
    √((h:ℝ)+1)*(accepted (fun y t d => t+d ∈ D (y+1)) N).card ≤ 12*(R:ℝ)*2^201*N := by
  apply list_bound x
  intro a
  obtain ⟨F,r,f⟩ := l (a+1) (Nat.succ_pos _)
  exact ⟨F,r,fun y _ _ u v w => f (y+1) (by omega) (by omega) w⟩

end
end ConjectureLab.Collatz.ClockLaw
