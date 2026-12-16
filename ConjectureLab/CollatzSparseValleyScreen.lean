module

public import ConjectureLab.CollatzSparseValleyBands

/-!
# Screening a binary block by a short integer calculation

A candidate must lie below the global cutoff and below the
local cutoff computed from its own block. With a verified floor
one can reject whole blocks, or in some cases the whole search.
The floor is explicit in every implication that uses it.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {P m k b j n z p : ℕ}

def compactAt (k P : ℕ) :=
  let S := Signal.make P
  let F := Farey.refine S P (Nat.clog 2 P) Farey.initial
  min (valleyLimit k P) (S.cutoff F k)

theorem Minimum.compact_at (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (long : 1 < P) (short : p < P) : z < compactAt k P :=
  lt_min (e.valley_limit few short) (e.signal few (Signal.safe P) (Farey.quick_covers long) short)

def localLimit (k b j : ℕ) :=
  min (2^(j+1)) (min (fastLimit k b) (compactAt k (bandPeriod k b j)))

theorem Minimum.local_bound (e : Minimum z p) (f : RunBound k b)
    (few : ABC.valleys p z ≤ k) (lo : 2^j ≤ z) (hi : z < 2^(j+1)) :
    z < localLimit k b j :=
  lt_min hi (lt_min (e.fast f few)
    (e.compact_at few (bandPeriod_gt k b j) (e.band_period f few lo hi)))

def screen (k b m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let prev := screen k b m j
    let upper := localLimit k b j
    if max m (2^j) < upper then max prev upper else prev

theorem screen_lt :
    z < screen k b m n ↔
      ∃ j < n, max m (2^j) < localLimit k b j ∧ z < localLimit k b j := by
  induction n with
  | zero => simp [screen]
  | succ n ih =>
    rw [screen]
    split
    next yes =>
      rw [lt_max_iff,ih]
      constructor
      · rintro (⟨j,lt,h⟩|h)
        · exact ⟨j,by omega,h⟩
        exact ⟨n,by omega,yes,h⟩
      rintro ⟨j,lt,h⟩
      rcases Nat.lt_succ_iff.mp lt |>.lt_or_eq with l|rfl
      · exact .inl ⟨j,l,h⟩
      exact .inr h.2
    next no =>
      rw [ih]
      constructor
      · rintro ⟨j,lt,h⟩
        exact ⟨j,by omega,h⟩
      rintro ⟨j,lt,h⟩
      rcases Nat.lt_succ_iff.mp lt |>.lt_or_eq with l|rfl
      · exact ⟨j,l,h⟩
      exact False.elim (no h.1)

def screenedLimit (k b m : ℕ) := screen k b m (startBits b)

theorem screened_le (k b m : ℕ) : screenedLimit k b m ≤ fastLimit k b := by
  by_contra! bad
  obtain ⟨j,_,_,h⟩ := screen_lt.mp bad
  exact h.not_ge ((min_le_right _ _).trans (min_le_left _ _))

theorem screened_zero :
    screenedLimit k b m = 0 ↔ ∀ j < startBits b, localLimit k b j ≤ max m (2^j) := by
  rw [screenedLimit,show (screen k b m (startBits b) = 0) ↔ ¬0 < screen k b m (startBits b) by omega,screen_lt]
  constructor
  · intro h j lt
    by_contra! bad
    exact h ⟨j,lt,bad,lt_of_le_of_lt (Nat.zero_le _) bad⟩
  rintro h ⟨j,lt,bad,_⟩
  exact bad.not_ge (h j lt)

theorem Minimum.screened (e : Minimum z p) (f : RunBound k b)
    (few : ABC.valleys p z ≤ k) (high : m ≤ z) : z < screenedLimit k b m := by
  have low := Nat.pow_log_le_self 2 e.pos.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have size := (e.valley_limit few (e.run_limit f few)).trans_le (valleyLimit_bits k b)
  have length := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_lt size)
  have small := e.local_bound f few low hi
  exact screen_lt.mpr ⟨_,length,(max_le high low).trans_lt small,small⟩

def Verified (m : ℕ) : Prop := ∀ x, 0 < x → x < m → ReachesOne step x

theorem Minimum.above (e : Minimum z p) (v : Verified m) (gt : 1 < z) : m ≤ z := by
  by_contra! bad
  obtain ⟨i,h⟩ := (reachesOne_iff_shortcut _).mp (v z e.pos bad)
  have a := e.never_drops i
  omega

theorem Verified.contains (v : Verified m) (f : RunBound k b) (h : probe k z = true) :
    z < screenedLimit k b m := by
  obtain ⟨gt,p,pp,loop,few,low⟩ := probe_iff.mp h
  have e : Minimum z p := ⟨by omega,pp,loop,low⟩
  exact e.screened f few (e.above v gt)

theorem Verified.exclusion (v : Verified m) (f : RunBound k b)
    (all : screenedLimit k b m = 0) : ¬Nontrivial k := by
  rw [Sieve.exhaustive (L:=screenedLimit k b m) (fun _ => v.contains f),all]
  simp

def screenedSearch (k b m : ℕ) := Sieve.search k (screenedLimit k b m)

theorem screened_hit (h : screenedSearch k b m = some z) :
    z < screenedLimit k b m ∧ 1 < z ∧ Rejoins k z z :=
  Sieve.search_hit h

theorem Verified.search (v : Verified m) (f : RunBound k b) :
    screenedSearch k b m = none ↔ ¬Nontrivial k := by
  rw [screenedSearch,Sieve.search_none,
    Sieve.exhaustive (L:=screenedLimit k b m) (fun _ => v.contains f)]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
