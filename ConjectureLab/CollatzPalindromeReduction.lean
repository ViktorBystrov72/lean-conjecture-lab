module

public import ConjectureLab.CollatzPalindromeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing convergence to the minima of long palindromic obstructions
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

/-- Both the position and the value of a minimum over the q inputs, excluding the exit. -/
structure Bottom (q x i m : ℕ) : Prop where
  index : i < q
  value : orbit shortcut i x = m
  least : ∀ j < q, m ≤ orbit shortcut j x

theorem Minimal.bottom (h : Minimal q x) : ∃ i m, Bottom q x i m := by
  obtain ⟨i,a,b⟩ := exists_min_image (range q) (fun j => orbit shortcut j x)
    (nonempty_range_iff.mpr (by have := h.long; omega))
  exact ⟨i,_,mem_range.mp a,rfl,fun j u => b j (mem_range.mpr u)⟩

theorem Bottom.pos (b : Bottom q x i m) (p : 0 < x) : 0 < m :=
  b.value ▸ shortcut_positive p i

theorem Minimal.narrow (h : Minimal q x) (p : 0 < x) : ¬Broad (q-1) x := by
  have := h.long
  exact (obstruction p).mpr ⟨0,q,by omega,h.high⟩

theorem Minimal.reach (h : Minimal q x) (p : 0 < x) (l : q < 12079) :
    ∃ t ≤ q-1+9169, orbit shortcut t x = 1 :=
  forced_visit p (by have := h.long; omega) (h.narrow p)

theorem misses_suffix (v : ¬ReachesOne step x) (t : ℕ) :
    ¬ReachesOne step (orbit shortcut t x) :=
  fun a => v (reachesOne_of_shortcut_meeting (k:=t) (l:=0) rfl a)

/-- Any counterexample leads to one of these long palindromes and to a minimum
that is itself a counterexample. The forward orbit of x need not contain the word. -/
theorem counterexample (p : 0 < x) (h : ¬ReachesOne step x) :
    ∃ q z i m, 12079 ≤ q ∧ 0 < z ∧ Minimal q z ∧ Bottom q z i m ∧
      3145728 ≤ m ∧ ¬ReachesOne step m := by
  obtain ⟨r,j,q,a⟩ := extension p
  have n : ¬ReachesOne step (2^r*x) := fun v =>
    h (reachesOne_of_shortcut_meeting (k:=0) (Partners.halves r x).1.symm v)
  have w := misses_suffix n j
  have u := shortcut_positive (by positivity : 0 < 2^r*x) j
  have b : 12079 ≤ q := by
    by_contra! v
    obtain ⟨t,_,e⟩ := a.reach u v
    exact w ((reachesOne_iff_shortcut _).mpr ⟨t,e⟩)
  obtain ⟨i,m,c⟩ := a.bottom
  have f := misses_suffix w i
  rw [c.value] at f
  exact ⟨q,_,i,m,b,u,a,c,Rounding.misses (c.pos u) f (t:=0),f⟩

theorem reduction :
    CollatzConjecture ↔ ∀ q x i m, 12079 ≤ q → 0 < x → Minimal q x → Bottom q x i m →
      3145728 ≤ m → ReachesOne step m := by
  refine ⟨fun h _ _ _ m _ _ _ _ p => h m (by omega),fun h x p => ?_⟩
  by_contra v
  obtain ⟨q,z,i,m,a,b,c,d,e,f⟩ := counterexample p v
  exact f (h q z i m a b c d e)

end
end ConjectureLab.Collatz.Palindrome
