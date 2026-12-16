module

public import ConjectureLab.CollatzBalancedClock

/-!
# The shortest possible maximum piece in a balanced certificate

The set of admissible cut positions is intrinsic to the input. Once
the prefix is valid, every later admissible position can be reached
from its last cut. Thus the largest gap is both necessary and sufficient.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners Delays Diagonal

variable {x i j a d L : ℕ}

/-- Both the endpoint and the odd count have to agree at a cut. -/
def ExactCut (x i : ℕ) : Prop := Path (2*i) i x (read x i)

theorem exact_zero (p : 0 < x) : ExactCut x 0 :=
  (Cuts.start (x:=x) (L:=0)).path p

theorem ExactCut.piece_iff_next (h : ExactCut x i) :
    Piece x i a ↔ ExactCut x (i+a) := by
  rw [piece_iff]
  unfold ExactCut Partners.Path at *
  rw [Nat.mul_add,shortcut_orbit_add,oddSteps_add,h.1,h.2,Nat.add_right_inj]

/-- Every slot before d is covered by a cut in the preceding L positions,
including that slot itself. No condition is placed on slots after d. -/
def Covered (x L d : ℕ) : Prop :=
  ∀ k < d, ∃ i ≤ k, k < i+L ∧ ExactCut x i

theorem Cuts.covered (h : Cuts x L d) (p : 0 < x) : Covered x L d := by
  induction h with
  | start => intro k hk; omega
  | @next i a c _ hi _ ih =>
    intro k hk
    by_cases g : k < i
    · exact ih k g
    exact ⟨i,by omega,by omega,c.path p⟩

theorem cuts_iff_covered (p : 0 < x) :
    Cuts x L d ↔ ExactCut x d ∧ Covered x L d := by
  refine ⟨fun c => ⟨c.path p,c.covered p⟩,?_⟩
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro ⟨g,c⟩
    cases d with
    | zero => exact .start
    | succ d =>
      obtain ⟨i,hi,lo,e⟩ := c d (by omega)
      have f : Cuts x L i := ih i (by omega) ⟨e,fun k hk => c k (by omega)⟩
      have w : i+(d+1-i) = d+1 := by omega
      have z : Piece x i (d+1-i) := e.piece_iff_next.mpr (by rwa [w])
      exact w ▸ f.next (by omega) (by omega) z

/-- All intrinsic cuts can be used simultaneously at any feasible limit. -/
theorem Cuts.refine (c : Cuts x L d) (p : 0 < x) (hi : i ≤ d)
    (e : ExactCut x i) : Cuts x L i :=
  (cuts_iff_covered p).mpr ⟨e,fun k hk => c.covered p k (by omega)⟩

/-- Any successful partition must bridge each gap between successive cuts. -/
theorem Cuts.gap_le (c : Cuts x L d) (p : 0 < x) (hj : j ≤ d)
    (gap : ∀ k, i < k → k < j → ¬ ExactCut x k) : j ≤ i+L := by
  by_contra! a
  obtain ⟨k,le,lt,e⟩ := c.covered p (i+L) (by omega)
  exact gap k (by omega) (by omega) e

theorem forecast_cuts_iff (p : 0 < x) :
    Cuts x L (forecast x) ↔ Arrival x (3*forecast x) ∧ Covered x L (forecast x) := by
  rw [cuts_iff_covered p,first_iff_path p,ExactCut,read_last p rfl]

end ConjectureLab.Collatz.Balanced
