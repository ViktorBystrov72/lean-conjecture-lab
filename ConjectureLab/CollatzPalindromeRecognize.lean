module

public import ConjectureLab.CollatzPalindromeCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer recognizer for minimal obstructions
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

theorem checkAll_iff {f : ℕ → Bool} :
    checkAll f n = true ↔ ∀ i < n, f i = true := by
  refine ⟨fun h _ a => all_true h a,?_⟩
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro h
    rw [checkAll,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i a => h i (by omega))⟩

theorem compare_residue :
    residue q < residue i ↔ 2^q*3^rank i < 2^i*3^rank q := by
  have e : 2^q*3^rank i < 2^i*3^rank q ↔ (2:ℝ)^q*3^rank i < 2^i*3^rank q := by
    norm_cast
  rw [e,← log_lt_log_iff (by positivity : (0:ℝ) < 2^q*3^rank i) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,residue,residue,diff,diff]
  constructor <;> intro h <;> linarith only [h]

def newLow (q : ℕ) : Bool :=
  decide (0 < q) && checkAll (fun i => decide (i = 0 ∨ 2^q*3^rank i < 2^i*3^rank q)) q

theorem newLow_iff : newLow q = true ↔ Record q := by
  simp only [newLow,Bool.and_eq_true,decide_eq_true_eq,checkAll_iff,← compare_residue,Record]
  refine ⟨fun h => ⟨h.1,fun i a b => (h.2 i b).resolve_left a.ne'⟩,?_⟩
  exact fun h => ⟨h.1,fun i b => (Nat.eq_zero_or_pos i).imp_right (fun a => h.2 i a b)⟩

def matchesCounts (q x : ℕ) : Bool :=
  decide (rank q = ones q x+1) && checkAll (fun i => decide (rank i = ones i x)) q

theorem counts_iff : matchesCounts q x = true ↔ Signature q x := by
  simp only [matchesCounts,Bool.and_eq_true,decide_eq_true_eq,checkAll_iff,Signature]

theorem recognize : (newLow q && matchesCounts q x) = true ↔ Minimal q x := by
  rw [Bool.and_eq_true,newLow_iff,counts_iff,minimal_iff]

end
end ConjectureLab.Collatz.Palindrome
