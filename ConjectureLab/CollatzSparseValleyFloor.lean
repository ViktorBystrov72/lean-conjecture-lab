module

public import ConjectureLab.CollatzSparseValleyScreen
public import ConjectureLab.CollatzRoundRange

/-!
# Local tests with a verified floor

The actual search below skips the blocks rejected by the local
bounds. Its elementary instance uses a previously proved floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {k m b z j p : ℕ}

theorem proved_floor : Verified 3145728 := by
  intro x pos lt
  obtain ⟨i,_,h⟩ := Rounding.range_hit pos lt
  exact (reachesOne_iff_shortcut _).mpr ⟨i,h⟩

def eligible (k b m z : ℕ) :=
  decide (m ≤ z ∧ z < localLimit k b (Nat.log 2 z)) && probe k z

theorem Verified.eligible_iff (v : Verified m) (f : RunBound k b) :
    eligible k b m z = true ↔ probe k z = true := by
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  intro yes
  obtain ⟨gt,p,pp,loop,few,low⟩ := probe_iff.mp yes
  have e : Minimum z p := ⟨by omega,pp,loop,low⟩
  exact ⟨e.above v gt,e.local_bound f few (Nat.pow_log_le_self 2 e.pos.ne')
    (Nat.lt_pow_succ_log_self (by decide) z)⟩

def localSearch (k b m : ℕ) :=
  (Sieve.pool (screenedLimit k b m)).find? (eligible k b m)

theorem local_hit (h : localSearch k b m = some z) :
    m ≤ z ∧ z < localLimit k b (Nat.log 2 z) ∧ 1 < z ∧ Rejoins k z z := by
  have a := List.find?_some h
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq] at a
  exact ⟨a.1.1,a.1.2,probe_iff.mp a.2⟩

theorem Verified.local_exclusion (v : Verified m) (f : RunBound k b) :
    localSearch k b m = none ↔ ¬Nontrivial k := by
  rw [localSearch,List.find?_eq_none,Sieve.exhaustive (L:=screenedLimit k b m)
    (fun _ => v.contains f)]
  constructor
  · rintro h ⟨z,small,yes⟩
    exact h z (Sieve.accepted_mem (Sieve.accept_iff.mpr ⟨small,yes⟩))
      ((v.eligible_iff f).mpr yes)
  intro no z _ yes
  have a := (v.eligible_iff f).mp yes
  exact no ⟨z,v.contains f a,a⟩

theorem local_elementary (k : ℕ) :
    localSearch k (elementaryExponent k) 3145728 = none ↔ ¬Nontrivial k :=
  proved_floor.local_exclusion (elementary_run_bound k)

theorem local_adaptive (input : IntervalInput) (k : ℕ) :
    localSearch k (jointExponent k) 3145728 = none ↔ ¬Nontrivial k :=
  proved_floor.local_exclusion (joint_run_bound input k)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
