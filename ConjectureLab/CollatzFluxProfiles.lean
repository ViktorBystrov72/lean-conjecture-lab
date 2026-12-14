module

public import ConjectureLab.CollatzFluxShortening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The profile of a finite set

The restricted maximum is stationary on the set after at
most one iteration per vertex. For increasing sets its values
eventually agree with the all-time maxima at each fixed target.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

theorem Supported.sum (a : Supported A F) : Summable F :=
  (hasSum_sum_of_ne_finset_zero a).summable

theorem profile_nonneg (A : Finset ℕ) : 0 ≤ profile A := confined_nonneg _ _

theorem profile_support (A : Finset ℕ) : Supported A (profile A) := confined_support _ _

theorem profile_sum (A : Finset ℕ) : Summable (profile A) := (profile_support A).sum

theorem profile_le (A : Finset ℕ) : profile A ≤ full := confined_le _ _

theorem profile_mono (h : A ⊆ C) : profile A ≤ profile C :=
  confined_mono h (card_le_card h)

theorem profile_stable (A : Finset ℕ) (h : A.card ≤ n) : confined A n = profile A :=
  (confined_le_profile A n).antisymm (confined_mono (Subset.refl _) h)

theorem profile_update (h : y ∈ A) : update (profile A) y = profile A y := by
  unfold profile
  rw [← confined_at h,profile_stable A (Nat.le_succ _)]
  rfl

theorem profile_supply (h : y ∈ A) : supply y ≤ profile A y :=
  (update_supply _ _).trans_eq (profile_update h)

theorem profile_good (A : Finset ℕ) : profile A ≤ update (profile A) := by
  intro y
  by_cases h : y ∈ A
  · exact (profile_update h).ge
  rw [profile_support A y h]
  exact (supply_nonneg y).trans (update_supply _ _)

theorem profile_price (A : Finset ℕ) : price (profile A) = changeSum (profile A) :=
  price_eq (profile_nonneg _) (profile_sum _) (profile_good _)

theorem profile_winner (hy : 0 < y) (h : Within A (root y) (clock y)) :
    profile A y = full y :=
  (profile_le _ _).antisymm ((full_origin hy).trans_le (profile_all h (read hy)))

theorem profile_limit {s : ℕ → Finset ℕ} (hs : ∀ x > 0, ∀ᶠ i in atTop, x ∈ s i)
    (y : ℕ) : ∀ᶠ i in atTop, profile (s i) y = full y := by
  rcases eq_or_ne y 0 with rfl|a
  · exact Eventually.of_forall fun i => (profile_le _ _).antisymm
      (full_zero.trans_le (profile_nonneg _ _))
  have hy := Nat.pos_of_ne_zero a
  have w : ∀ᶠ i in atTop, ∀ t ∈ range (clock y+1),
      orbit shortcut t (root y) ∈ s i :=
    (eventually_all_finset _).mpr fun t _ => hs _ (shortcut_positive (root_pos hy) t)
  exact w.mono fun _ h => profile_winner hy
    ⟨root_pos hy,fun _ l => h _ (mem_range.mpr (Nat.lt_succ_of_le l))⟩

end
end Flux
end ConjectureLab.Collatz
