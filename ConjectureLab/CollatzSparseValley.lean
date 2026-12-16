module

public import ConjectureLab.CollatzSparseValleyRows

/-!
# Run budgets, Farey cutoffs and finite valley searches

The procedures are executable with integers. Their soundness
needs no Diophantine approximation hypothesis. For completeness
one may use Positive.elementary_run_bound with no external input,
or the asymptotically smaller joint exponent with the explicit
rational Evertse–Ferretti interval theorem.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open _root_.ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x z n k t d i y p s m : ℕ}

namespace RationalIntervalTheorem

theorem valley_budget (ef : RationalIntervalTheorem) (clock : Delays.Clock x t d)
    (size : x < 2^n) (few : PrefixRuns.count t x ≤ k) :
    d+n ≤ 2^jointExponent k*n ∧ t+n < 2*(2^jointExponent k*n) ∧
      t+d+2*n < 3*(2^jointExponent k*n) :=
  (joint_run_bound ef.intervals.input k).clock clock size few

theorem valley_limit (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    let b := jointExponent k
    p < runLimit b ∧ ∃ i < p, Minimum (orbit shortcut i x) p ∧
      orbit shortcut i x < fastLimit k b ∧ orbit shortcut i x < sharpLimit k b := by
  obtain ⟨j,jp,e,h⟩ := rotated px pp loop
  have f := joint_run_bound ef.intervals.input k
  have cut := e.sharp f (h.le.trans few)
  exact ⟨cut.1,j,jp,e,e.fast f (h.le.trans few),cut.2.1⟩

theorem valley_order (ef : RationalIntervalTheorem) (e : Minimum z p)
    (few : ABC.valleys p z ≤ k) (high : k*(bracket (jointExponent k)).q ≤ z)
    (i : ℕ) (ps : 0 < s) (sp : s < p) (nd : ¬(bracket (jointExponent k)).q ∣ s)
    (A B : ℕ) :
    let F := bracket (jointExponent k)
    let y := orbit shortcut i z
    ((oddSteps s y+A)*F.q < s*F.a+B*F.q ∧ 3^A*orbit shortcut s y < 3^B*y) ∨
      (s*F.a+B*F.q < (oddSteps s y+A)*F.q ∧ 3^B*y < 3^A*orbit shortcut s y) := by
  have f := joint_run_bound ef.intervals.input k
  have v := bracket_covers (jointExponent k)
  exact e.order few v.toValid ((e.run_limit f few).trans_le v.span) high i ps sp nd A B

theorem valley_sizes (ef : RationalIntervalTheorem) (odd : z%2=1)
    (small : z < fastLimit k (jointExponent k)) (v : Visit z i y t d) (few : i ≤ k) :
    let b := jointExponent k
    y < 2^(2^b*startBits b) ∧ t < runLimit b ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤
        2^(2^b*startBits b)) :=
  (joint_run_bound ef.intervals.input k).fast_sizes odd small v few

theorem valley_exclusion (ef : RationalIntervalTheorem) (k : ℕ) :
    adaptiveSearch k = none ↔ ¬Positive.Nontrivial k :=
  adaptive_exclusion ef.intervals.input k

theorem valley_fast (ef : RationalIntervalTheorem) (k : ℕ) :
    fastSearch k (jointExponent k) = none ↔ ¬Positive.Nontrivial k :=
  fast_adaptive ef.intervals.input k

theorem valley_local (ef : RationalIntervalTheorem) (k : ℕ) :
    localSearch k (jointExponent k) 3145728 = none ↔ ¬Positive.Nontrivial k :=
  local_adaptive ef.intervals.input k

theorem valley_screen (ef : RationalIntervalTheorem) (v : Verified m)
    (rows : ∀ j < startBits (jointExponent k),
      localLimit k (jointExponent k) j ≤ max m (2^j)) :
    ¬Positive.Nontrivial k :=
  v.exclusion (joint_run_bound ef.intervals.input k) (screened_zero.mpr rows)

end RationalIntervalTheorem
end
end ConjectureLab.Collatz.Sparse.HeightGrid
