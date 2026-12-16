module

public import ConjectureLab.CollatzOctaveWindows

/-!
# Applying the octave window count to ordinary Collatz returns

The statement permits a return based at an even input. All high inputs
are counted as distinct values, with the strict threshold twice the floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {m M n k t x u w : ℕ} {Y T : ℕ → ℕ}

namespace Octave

theorem count_high (r : Run Y T) (v : ∀ k, m ≤ orbit step k (Y 0))
    (p : 0 < m) (n : ℕ) :
    count m Y n = (exceed (2*m) Y n).card := by
  have f (i : ℕ) (_ : i ∈ range n) :
      flag m (Y i) = if 2*m < Y i then 1 else 0 := by
    have b : m ≤ Y i := by simpa only [(r.follow i).1] using v (T i+i)
    have o := r.odd i
    simp only [flag,low_iff p b]
    split <;> split <;> omega
  rw [count,sum_congr rfl f,sum_boole]
  rfl

end Octave

/-- An upper bound on the unfilled part of the high-input budget. -/
theorem High.octave_windows (a : High m x k) (p : 2^71 ≤ m) (q : m ≤ M)
    (c : counts k x = (t,n)) (f : 0 < n) (e : orbit step k x = x)
    (simple : Set.InjOn (fun j => orbit step j x) (range k))
    (z : u ≤ w) (s : w ≤ 94) :
    u*n ≤ w*(largeOdds (2*m) x k).card + Octave.budget M w u := by
  have h : 0 < m := by omega
  have d := duration c
  obtain ⟨Y,T,r,inj,loc,_⟩ := a.simple_inputs h c f simple
  obtain ⟨i,_,b⟩ := loc 0 f
  have g (j : ℕ) : m ≤ orbit step j (Y 0) := by
    rw [b,← travel]
    obtain ⟨l,t₀,v⟩ := lap_reduce (by omega) e (i+j)
    exact v ▸ a l t₀.le
  have v := Octave.cyclic r g p q z s f (Octave.odd_period r b c e) inj
  rw [Octave.count_high r g h] at v
  refine v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left w ?_) _)
  apply card_le_card_of_injOn Y _ (inj.mono (filter_subset _ _))
  intro j hj
  obtain ⟨l,t₀⟩ := mem_filter.mp hj
  obtain ⟨k₀,p₀,b₀⟩ := loc j (mem_range.mp l)
  exact mem_image.mpr ⟨k₀,mem_filter.mpr ⟨mem_range.mpr p₀,by
    rw [← b₀]
    exact ⟨r.odd j,t₀⟩⟩,b₀.symm⟩

end ConjectureLab.Collatz.Returns
