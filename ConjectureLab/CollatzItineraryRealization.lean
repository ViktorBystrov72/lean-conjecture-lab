module

public import ConjectureLab.CollatzItinerarySeeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exact language at large depth

For each specified deep enough depth, the same 9(n+1) lists of
n+1 visits occur. With depth free to increase, require in addition a
starting congruence and a prescribed subsequent target prime to three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

variable {v : List ℕ} {x a n M y : ℕ}

theorem exact_depth (len : v.length=n+1) (deep : 48*n+13 ≤ a) :
    v ∈ catalogue (n+1) ↔ ∃ x, Reads x a v := by
  constructor
  · intro h
    obtain ⟨z,_,f⟩ := forcing_head h
    let A := a-(24*n+1)
    have e : a=A+(24*n+1) := by omega
    rw [e]
    exact ⟨z*3^A,f _ _ (by omega) (Nat.mul_div_cancel _ (by positivity))⟩
  · rintro ⟨x,r⟩
    exact r.listed len (by omega)

/-- The same depth can be chosen for every residue, as can the
time and odd count to the target. The visits finish by time 38n. -/
theorem realize_list (m : v ∈ catalogue (n+1)) (pm : 0 < M) (u : ¬3 ∣ y) (B : ℕ) :
    ∃ a t d, B ≤ a ∧ 38*n < t ∧ ∀ c, ∃ x, x ≡ c [MOD M] ∧ Reads x a v ∧
      (∀ k ≤ 38*n, B < path x k) ∧ Path t d x y := by
  obtain ⟨z,p,h⟩ := forcing_head m
  obtain ⟨A,t,d,large,f⟩ := target_head p pm u (B+y+1+38*n+24*n+12)
  have high {x} (s : x/3^A=z) : ∀ k ≤ 38*n, B+y+1 ≤ path x k :=
    high_block p s (by omega)
  have lt : 38*n < t := by
    obtain ⟨x,_,w,_,r⟩ := f 0
    by_contra! k
    have q : B+y+1 ≤ orbit shortcut t x := high w t k
    rw [r.1] at q
    omega
  refine ⟨A+(24*n+1),t,d,by omega,lt,fun c => ?_⟩
  obtain ⟨x,_,w,res,r⟩ := f c
  exact ⟨x,res,h _ _ (by omega) w,fun k lk => lt_of_lt_of_le (by omega) (high w k lk),r⟩

theorem large_depth (h : Reads x a v) (p : 2^20*3^n ≤ x) : n ≤ a := by
  obtain ⟨c,w,rfl,g⟩ := h
  obtain ⟨_,m,s⟩ := g.first
  have b := (small_words _ m).2
  by_contra! lt
  have q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) lt.le) b.le
  rw [mul_comm _ (2^20)] at q
  exact (show x < _ from (cylinder_bounds s).2).not_ge (q.trans p)

theorem high_iff (len : v.length=n+1) :
    v ∈ catalogue (n+1) ↔ ∀ B : ℕ, ∃ x a, B < x ∧ Reads x a v := by
  constructor
  · intro h B
    obtain ⟨a,t,d,_,_,f⟩ := realize_list h (by decide : 0 < 1) (by decide : ¬3 ∣ 1) B
    obtain ⟨x,_,r,hi,_⟩ := f 0
    exact ⟨x,a,hi 0 (Nat.zero_le _),r⟩
  · intro h
    obtain ⟨_,_,p,r⟩ := h (2^20*3^(48*n))
    exact r.listed len (large_depth r p.le)


end
end Itinerary
end ConjectureLab.Collatz
