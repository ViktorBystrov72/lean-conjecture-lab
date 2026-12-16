module

public import ConjectureLab.CollatzSparseWindow

/-!
# Verifying a two-run table in independent slices

Every slice checks a contiguous interval of lengths of the first
odd run. Halving the interval preserves the exact boolean test.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {n m B C L N i len : ℕ}

namespace TwoRuns

theorem through_iff {f : ℕ → Bool} :
    through f n=true ↔ ∀ i < n, f i=true := by
  refine ⟨fun h _ lt => through_ok h lt,?_⟩
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro h
    rw [through,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i l => h i (by omega))⟩

def slice (n C L B i len : ℕ) : Bool :=
  let W := 2^(B+1+C)
  through (fun j => through (fun u =>
    let R := residue W B (i+j) (u+1)
    decide (R ≤ L ∨ 2^n < R)) C) len

theorem combine (left : slice n C L B i (len/2)=true)
    (right : slice n C L B (i+len/2) (len-len/2)=true) :
    slice n C L B i len=true := by
  unfold slice at *
  dsimp only at *
  rw [through_iff] at left right ⊢
  intro j lt
  rcases lt_or_ge j (len/2) with lo|hi
  · exact left j lo
  have u := right (j-len/2) (by omega)
  rwa [show i+len/2+(j-len/2)=i+j by omega] at u

end TwoRuns

def windowGuard (m n C B N : ℕ) : Bool :=
  let W := 2^(B+1+C)
  decide (200 ≤ 2^m ∧ n ≤ B ∧ 200*n+117*B ≤ 200*N+396 ∧
    317*n < 200*m+198*(C+1) ∧ (3*TwoRuns.inverse W)%W=1%W)

theorem Window.slices (guard : windowGuard m n C B N=true)
    (rows : TwoRuns.slice n C (2^m) B 0 (n+1)=true) : Window m n B N := by
  unfold windowGuard at guard
  dsimp only at guard
  rw [decide_eq_true_eq] at guard
  obtain ⟨big,bn,size,low,inv⟩ := guard
  apply Window.checked (C:=C)
  rw [windowTest,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨big,bn,size⟩,?_⟩
  unfold TwoRuns.check
  dsimp only
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨bn,low,inv⟩,?_⟩
  simpa only [TwoRuns.slice,Nat.zero_add] using rows

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
