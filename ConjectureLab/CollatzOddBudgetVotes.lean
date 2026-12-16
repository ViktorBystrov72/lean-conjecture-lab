module

public import ConjectureLab.CollatzOddBudget

/-!
# Recovering both labels at a common horizon

Every clean guard block reads the actual pair at its right endpoint.
Continuing these short decoded paths to a common horizon gives a strict
majority for the true pair. Neither the ballot nor the tally depends on
the number of omitted low bits.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays
open scoped Classical

variable {x y z v r i j L M a b q W R s u t d : ℕ}

/-- A reading at q+r, followed by k shortcut steps. -/
def Vote (W r M k u z : ℕ) : Prop :=
  ∃ a y, Read W r M a y ∧ a + oddSteps k y = u ∧ orbit shortcut k y = z

theorem Vote.unique (p : Vote W r M i u z) (h : Vote W r M i v y) :
    u = v ∧ z = y := by
  obtain ⟨a,w,e,rfl,rfl⟩ := p
  obtain ⟨b,c,f,rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := e.unique f
  exact ⟨rfl,rfl⟩

theorem clean_vote (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (large : 2*3^M ≤ 2^L) (cap : oddSteps (q+R) x ≤ M)
    (h : i+L ≤ R) (flat : oddSteps (q+i+L) x = oddSteps (q+i) x) :
    Vote W (i+L) M (R-(i+L)) (oddSteps (q+R) x) (orbit shortcut (q+R) x) := by
  have l := (oddSteps_mono (show q+i+L ≤ q+R by omega) x).trans cap
  refine ⟨_,_,read lo hi large l flat,?_⟩
  rw [show q+R=q+i+L+(R-(i+L)) by omega,oddSteps_add (q+i+L) (R-(i+L)),
    shortcut_orbit_add (q+i+L) (R-(i+L))]
  exact ⟨rfl,rfl⟩

/-- Number of ballots for (u,z) among the first j disjoint windows. -/
noncomputable def votes (W L M R u z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => votes W L M R u z j +
      if Vote W (j*L+L) M (R-(j*L+L)) u z then 1 else 0

/-- In fact only the odd inputs after q can spoil a window. -/
theorem margin (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (large : 2*3^M ≤ 2^L) (cap : oddSteps (q+R) x ≤ M) (h : j*L ≤ R) :
    j + oddSteps q x ≤
      votes W L M R (oddSteps (q+R) x) (orbit shortcut (q+R) x) j + oddSteps (q+j*L) x ∧
    ∀ u z, votes W L M R u z j + oddSteps q x > oddSteps (q+j*L) x →
      u = oddSteps (q+R) x ∧ z = orbit shortcut (q+R) x := by
  induction j with
  | zero =>
    simp [votes]
  | succ j ih =>
    rw [Nat.succ_mul] at h ⊢
    rw [← Nat.add_assoc]
    obtain ⟨p,e⟩ := ih (by omega)
    have step := oddSteps_mono (Nat.le_add_right (q+j*L) L) x
    by_cases flat : oddSteps (q+j*L+L) x = oddSteps (q+j*L) x
    · have ok := clean_vote lo hi large cap h flat
      constructor
      · rw [votes,ite_eq_left ok]
        omega
      intro u z a
      rw [votes] at a
      split at a
      · rename_i g
        exact g.unique ok
      exact e _ _ (by omega)
    · constructor
      · rw [votes]
        omega
      intro u z a
      rw [votes] at a
      split at a <;> exact e _ _ (by omega)

/-- The decoding rule. An odd budget through the horizon suffices,
even if the orbit never visits one. -/
theorem majority (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (large : 2*3^M ≤ 2^L) (cap : oddSteps (q+R) x ≤ M)
    (h : (2*M+1)*L ≤ R) (u z : ℕ) :
    M < votes W L M R u z (2*M+1) ↔
      u = oddSteps (q+R) x ∧ z = orbit shortcut (q+R) x := by
  obtain ⟨p,e⟩ := margin lo hi large cap h
  have l := (oddSteps_mono (Nat.add_le_add_left h q) x).trans cap
  constructor
  · intro g
    exact e u z (by omega)
  rintro ⟨rfl,rfl⟩
  omega

/-- The omitted lengths q and s can even differ. -/
theorem common (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (lo' : 2^s*W ≤ y) (hi' : y < 2^s*(W+1))
    (large : 2*3^M ≤ 2^L) (cap : oddSteps (q+R) x ≤ M)
    (cap' : oddSteps (s+R) y ≤ M) (h : (2*M+1)*L ≤ R) :
    oddSteps (q+R) x = oddSteps (s+R) y ∧
    orbit shortcut (q+R) x = orbit shortcut (s+R) y :=
  (majority lo' hi' large cap' h _ _).mp ((majority lo hi large cap h _ _).mpr ⟨rfl,rfl⟩)

end ConjectureLab.Collatz.OddBudget
