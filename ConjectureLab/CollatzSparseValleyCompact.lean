module

public import ConjectureLab.CollatzSparseValleyRefine

/-!
# A search using a compact rational cutoff

The digit approximation and the batched mediants are evaluated
before the sieve. All search functions take integers only.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {k b z i y t d p : ℕ}

theorem runLimit_gt (b : ℕ) : 1 < runLimit b := by
  unfold runLimit
  exact lt_of_lt_of_le (by omega : 1<296+64*b)
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

def fastLimit (k b : ℕ) :=
  let P := runLimit b
  let S := Signal.make P
  let F := Farey.refine S P (Nat.clog 2 P) Farey.initial
  min (valleyLimit k P) (S.cutoff F k)

theorem fastLimit_eq (k b : ℕ) :
    fastLimit k b = min (valleyLimit k (runLimit b))
      ((Signal.make (runLimit b)).cutoff (bracket b) k) := by
  rw [bracket,← Farey.quick_eq (runLimit_gt b)]
  rfl

theorem fastLimit_tight (k b : ℕ) :
    100*((fastLimit k b-1:ℕ):ℝ)*LogTwoThree.diff (bracket b).q (bracket b).a ≤ 101*k := by
  rw [fastLimit_eq]
  have v := bracket_covers b
  apply le_trans _ ((Signal.safe (runLimit b)).tight v k)
  apply mul_le_mul_of_nonneg_right _ v.gaps.1.le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right (min_le_right _ _) 1)
    (by norm_num)

theorem Minimum.fast (e : Minimum z p) (f : RunBound k b)
    (few : ABC.valleys p z ≤ k) : z < fastLimit k b := by
  have small := e.run_limit f few
  rw [fastLimit_eq]
  exact lt_min (e.valley_limit few small)
    (e.signal few (Signal.safe (runLimit b)) (bracket_covers b) small)

theorem RunBound.fast_contains (f : RunBound k b) (yes : probe k z = true) :
    z < fastLimit k b := by
  obtain ⟨gt,p,pp,loop,few,low⟩ := probe_iff.mp yes
  have e : Minimum z p := ⟨by omega,pp,loop,low⟩
  exact e.fast f few

theorem RunBound.fast_sizes (f : RunBound k b) (odd : z%2=1)
    (small : z < fastLimit k b) (v : Visit z i y t d) (few : i ≤ k) :
    y < 2^(2^b*startBits b) ∧ t < runLimit b ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤
        2^(2^b*startBits b)) :=
  f.probe_sizes odd (small.trans_le (min_le_left _ _)) v few

def fastSearch (k b : ℕ) := Sieve.search k (fastLimit k b)

theorem fast_hit (h : fastSearch k b = some z) :
    z < fastLimit k b ∧ 1 < z ∧ Rejoins k z z :=
  Sieve.search_hit h

theorem RunBound.fast_exclusion (f : RunBound k b) :
    fastSearch k b = none ↔ ¬Nontrivial k := by
  rw [fastSearch,Sieve.search_none,Sieve.exhaustive (L:=fastLimit k b) (fun _ => f.fast_contains)]

theorem fast_elementary (k : ℕ) :
    fastSearch k (elementaryExponent k) = none ↔ ¬Nontrivial k :=
  (elementary_run_bound k).fast_exclusion

theorem fast_adaptive (input : IntervalInput) (k : ℕ) :
    fastSearch k (jointExponent k) = none ↔ ¬Nontrivial k :=
  (joint_run_bound input k).fast_exclusion

theorem fast_small (small : k < 2^57) :
    fastSearch k (jointExponent k) = none ↔ ¬Nontrivial k := by
  have h : Nat.log 2 k < 57 := by
    rcases Nat.eq_zero_or_pos k with rfl|pk
    · simp
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.pow_log_le_self 2 pk.ne').trans_lt small)
  have r : saving k = 0 := by unfold saving; dsimp only; omega
  rw [jointExponent,exponent,ite_eq_left r,min_eq_left (show elementaryExponent k ≤ k from min_le_left _ _)]
  exact fast_elementary k

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
