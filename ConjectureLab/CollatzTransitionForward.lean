module

public import ConjectureLab.CollatzTransitionReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Testing the true suffix at a proposed minimum

Keep the lower inequality at the final word by accumulating a
factor of three for each odd input. Discard a candidate as soon
as the rest of its path drops below the proposed minimum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {f : Entry} {m k e A B z : ℕ}

def forward (m B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, A, x => decide (m ≤ x) && decide (A ≤ B*x)
  | k+1, A, x => decide (m ≤ x) &&
      forward m B k (if x%2=0 then A else 3*A) (shortcut x)

theorem forward_check (hi : ∀ l ≤ k, m ≤ orbit shortcut l z)
    (endpt : 3^oddSteps k z*A ≤ B*orbit shortcut k z) :
    forward m B k A z = true := by
  induction k generalizing z A with
  | zero =>
    simp only [forward,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hi 0 le_rfl,by simpa [oddSteps,orbit] using endpt⟩
  | succ k ih =>
    rw [forward,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨hi 0 (Nat.zero_le _),ih (fun l hl => hi (l+1) (by omega)) ?_⟩
    rw [orbit,oddSteps,pow_add,mul_assoc] at endpt
    split at endpt <;> rename_i h <;> simpa [h] using endpt

theorem Forward.check (h : Forward m k A B) : forward m B k A m = true :=
  forward_check h.1 h.2

def testAt (f : Entry) (k e m : ℕ) : Bool :=
  decide (8192 ≤ m) && decide (m < 72000) &&
  forward m (3^f.2.2.2) (f.2.2.1-k) (3^e*f.2.1) m &&
  backward m f.1 k e m

def scan (f : Entry) (k e : ℕ) : Bool :=
  let s := band f.1 k e
  decide (k ≤ f.2.2.1) && decide (8179 ≤ s) && decide (s ≤ 72012) &&
    (List.range 27).any (fun r => testAt f k e (s+r-13))

theorem Test.check (h : Test f k e m) : scan f k e = true := by
  have hi := h.high
  have low := h.low
  have l := h.left
  have r := h.right
  have ok : testAt f k e m = true := by
    simp only [testAt,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨low,hi⟩,h.tail.check⟩,h.head.check⟩
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  have w : m+13-band f.1 k e < 27 := by omega
  refine ⟨⟨⟨h.short,by omega⟩,by omega⟩,_,w,?_⟩
  rwa [show band f.1 k e+(m+13-band f.1 k e)-13=m by omega]

end
end Transitions
end ConjectureLab.Collatz
