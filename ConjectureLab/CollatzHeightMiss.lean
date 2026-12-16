module

public import ConjectureLab.CollatzHeightRange
public import ConjectureLab.CollatzReturnObstruction

/-!
# Excursions on possibly nonperiodic orbits

Only the high floor is needed. In particular the proof does not assume
that a start failing to reach one returns to its original value.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Contacts

variable {Y T : ℕ → ℕ} {m x : ℕ}

theorem Run.sliding (r : Run Y T) (p : 2^71 ≤ m) (w : m < 2^75)
    (h : ∀ k, m ≤ orbit step k (Y 0)) (s : ℕ) :
    ∃ A : Finset ℕ, 174133287 ≤ A.card ∧ ∀ y ∈ A, y%2 = 1 ∧ 31*m < 10*y ∧
      ∃ i, s ≤ i ∧ i < s+72057431991 ∧ Y i = y := by
  have f : ∀ k, m ≤ orbit step k (Y (s+0)) := by
    intro k
    rw [add_zero,← (r.follow s).1,← travel]
    exact h _
  obtain ⟨A,d,v⟩ := (r.shift s).large_set p w f
  refine ⟨A,d,fun y b => ?_⟩
  obtain ⟨o,l,i,u,e⟩ := v y b
  exact ⟨o,l,s+i,by omega,by omega,e⟩

/-- Leaving the band once requires a much shorter window. -/
theorem Run.outside (r : Run Y T) (p : 2^71 ≤ m) (w : m < 2^75)
    (h : ∀ k, m ≤ orbit step k (Y 0)) (s : ℕ) :
    ∃ i, s ≤ i ∧ i < s+63350767666 ∧ 31*m < 10*Y i := by
  have f : ∀ k, m ≤ orbit step k (Y (s+0)) := by
    intro k
    rw [add_zero,← (r.follow s).1,← travel]
    exact h _
  have u : Set.InjOn (fun i => Y (s+i)) (range 63350767666) := by
    intro i l j v e
    have a := mem_range.mp l
    have b := mem_range.mp v
    rcases lt_trichotomy i j with t|t|t
    · exact (r.separated (fun k => p.trans (h k)) (Nat.add_lt_add_left t s) (by omega) e).elim
    · exact t
    exact (r.separated (fun k => p.trans (h k)) (Nat.add_lt_add_left t s) (by omega) e.symm).elim
  have v := (r.shift s).frequency p w u (fun i _ => ((r.shift s).follow i).1 ▸
    f (T (s+i)-T s+i))
  obtain ⟨i,b⟩ := card_pos.mp (show 0 < (excursions (fun i => Y (s+i)) m 63350767666).card by
    omega)
  obtain ⟨l,t⟩ := mem_filter.mp b
  have := mem_range.mp l
  exact ⟨s+i,by omega,by omega,t⟩

/-- Choose the floor at the beginning of a verified prefix. -/
theorem Verified.sliding (v : Verified m) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (bad : ¬ ReachesOne step (Y 0)) (s : ℕ) :
    ∃ A : Finset ℕ, 174133287 ≤ A.card ∧ ∀ y ∈ A, y%2 = 1 ∧ 31*m < 10*y ∧
      ∃ i, s ≤ i ∧ i < s+72057431991 ∧ Y i = y :=
  r.sliding p w (fun k => v.high (by have := r.odd 0; omega) bad k k le_rfl) s

/-- For the least miss, use its own size as the floor. -/
theorem least_excursions (b : LeastMiss x) (p : 2^71 ≤ x) (w : x < 2^75) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ Y 0 = x ∧ ∀ s,
      ∃ A : Finset ℕ, 174133287 ≤ A.card ∧ ∀ y ∈ A, y%2 = 1 ∧ 31*x < 10*y ∧
        ∃ i, s ≤ i ∧ i < s+72057431991 ∧ Y i = y := by
  obtain ⟨Y,T,r,o⟩ := run_exists (show x%2=1 by have := (least_profile b).1; omega)
  exact ⟨Y,T,r,o,(least_verified b).sliding p w r (by rw [o]; exact b.miss)⟩

end ConjectureLab.Collatz.Returns
