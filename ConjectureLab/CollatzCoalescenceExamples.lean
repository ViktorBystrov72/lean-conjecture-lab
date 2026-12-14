module

public import ConjectureLab.CollatzCoalescenceLonger
public import ConjectureLab.CollatzCoalescenceFraction

/-!
# Leading coefficients for lengths two through twelve
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Filter Finset
open scoped Topology

variable {L h p m q : ℕ}

theorem coefficients (c : Cut L h p) (n : (seeds L h p).card = m) (w : 0 < m) :
    minimum L = p ∧ multiplicity L = m := by
  have e := c.minimum_eq (card_pos.mp (w.trans_eq n.symm))
  refine ⟨e,?_⟩
  have a := minimum_cut L
  rw [e] at a
  rw [multiplicity,e,same_number a c,n]

theorem row2 : minimum 1 = 1 ∧ multiplicity 1 = 1 :=
  coefficients cut2 (by rw [seeds2]; decide) (by decide)

theorem row3 : minimum 2 = 2 ∧ multiplicity 2 = 1 :=
  coefficients cut3 (by rw [seeds3]; decide) (by decide)

theorem row4 : minimum 3 = 3 ∧ multiplicity 3 = 2 :=
  coefficients cut4 (by rw [seeds4]; decide) (by decide)

theorem row5 : minimum 4 = 3 ∧ multiplicity 4 = 1 :=
  coefficients cut5 (by rw [seeds5]; decide) (by decide)

theorem row6 : minimum 5 = 4 ∧ multiplicity 5 = 1 :=
  coefficients cut6 (by rw [seeds6]; decide) (by decide)

theorem row7 : minimum 6 = 5 ∧ multiplicity 6 = 1 :=
  coefficients cut7 (by rw [seeds7]; decide) (by decide)

theorem row8 : minimum 7 = 6 ∧ multiplicity 7 = 9 :=
  coefficients cut8 (by rw [seeds8]; decide) (by decide)

theorem row9 : minimum 8 = 6 ∧ multiplicity 8 = 5 :=
  coefficients cut9 (by rw [seeds9]; decide) (by decide)

theorem row10 : minimum 9 = 6 ∧ multiplicity 9 = 2 :=
  coefficients cut10 (by rw [seeds10]; decide) (by decide)

theorem row11 : minimum 10 = 6 ∧ multiplicity 10 = 1 :=
  coefficients cut11 (by rw [seeds11]; decide) (by decide)

theorem row12 : minimum 11 = 7 ∧ multiplicity 11 = 2 :=
  coefficients cut12 (by rw [seeds12]; decide) (by decide)

/-- Conditional on belonging to the given fibre, the fraction of starts
whose next neighbour also belongs is asymptotic to (d+1)/(k-d). -/
theorem pair_limit (v : 0 < q) {D Y : ℕ → ℕ}
    (w : ∀ᶠ k : ℕ in atTop, 0 < D k ∧ (1+D k)^q ≤ k^(q-1) ∧ ¬3 ∣ Y k) :
    Tendsto (fun k => fraction 1 k (1+D k) (Y k) *
      ((↑(k-D k):ℝ)/(D k+1:ℝ))) atTop (𝓝 1) := by
  have f := fraction_limit cut2 v w
  simp only [fraction_pair,seeds2,card_singleton,Nat.cast_one] at f
  exact f

end ConjectureLab.Collatz.Coalescence
