module

public import ConjectureLab.CollatzPrimitiveOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every leading block occurs with bounded gaps in the primitive classes

The gap is measured in odd inputs. The bound depends only on the
requested binary block. At the selected depth all representatives
of that primitive class have the block, and their entire trajectories
lie above any prescribed floor, once the depth is large enough.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m i j k d t x y : ℕ}

private theorem retain (eq : y / 2^i = 4*m+2)
    (a : (4*m+4)*y ≤ (4*m+4+1)*(2^k*x))
    (b : (4*m+4)*(2^k*x) ≤ (4*m+4+1)*y)
    (hi : m < x) : ∃ j : ℕ, x / 2^j = m := by
  have lo := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mp eq.ge
  have up := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mp
    (show y / 2^i < 4*m+2+1 by omega)
  have small : m*2^(i+2) ≤ 2^k*x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*m+4+1 by omega)
    rw [pow_add]
    have l := (Nat.mul_le_mul_left (4*m+4) lo).trans a
    linarith only [l,Nat.zero_le (m*2^i),Nat.zero_le (2^i)]
  have large : 2^k*x < (m+1)*2^(i+2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*m+4)
    rw [pow_add]
    have u := b.trans_lt (Nat.mul_lt_mul_of_pos_left up (by omega))
    linarith only [u,Nat.zero_le (2^i)]
  have le : k ≤ i+2 := by
    by_contra! lt
    apply large.not_ge
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lt.le) hi
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
  rw [hr,pow_add,mul_left_comm] at small
  rw [hr,pow_add,mul_left_comm (m+1)] at large
  refine ⟨r,le_antisymm (Nat.le_of_lt_succ ?_) ?_⟩
  · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (Nat.lt_of_mul_lt_mul_left large)
  · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (Nat.le_of_mul_le_mul_left small (Nat.two_pow_pos _))

/-- The suffix cancellation keeps track of the odd depth of the state
where the requested block occurs. -/
private theorem in_window (pn : 0 < n) (m K N : ℕ)
    (avail : ∀ x ≥ N, ∃ i j : ℕ, j ≤ K ∧ x / (2 ^ i * 3 ^ j) = m)
    (big : ∀ t, d ≤ t → N ≤ orbit shortcut t n) :
    ∃ t i, d ≤ oddSteps t n ∧ oddSteps t n ≤ d+K ∧ orbit shortcut t n / 2^i = m := by
  obtain ⟨r,h⟩ := odd_clock pn (d+K)
  obtain ⟨i,j,l,e⟩ := avail _ (big r (by have := oddSteps_le r n; omega))
  obtain ⟨p,s,len,q⟩ := oddSteps_suffix (show j ≤ oddSteps r n by omega)
  have a := (shortcut_digit_split s (orbit shortcut p n)).2.2
  rw [q,← shortcut_orbit_add,← len] at a
  rw [Nat.mul_comm,← Nat.div_div_eq_div_mul,← a,Nat.div_div_eq_div_mul,← pow_add] at e
  rw [len,oddSteps_add,q] at h
  exact ⟨p,s+i,by omega,by omega,e⟩


/-- The same window length works in every escaping component and for
every floor. Its starting threshold may depend on both. -/
theorem head_windows (m : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → InjectiveOrbit n → ∀ B : ℕ, ∃ D : ℕ,
      ∀ d ≥ D, ∃ j, d ≤ j ∧ j ≤ d+K ∧
        ∀ k x, Core n j k x →
          (∀ r, B ≤ orbit shortcut r x) ∧ ∃ i, x / 2^i = m := by
  obtain ⟨N,K,a⟩ := Choices.smooth_prefix_bounded (4*m+2) (by omega)
  refine ⟨K,fun n pn inj B => ?_⟩
  obtain ⟨S,s⟩ := (injectiveOrbit_iff_escape n).mp inj N
  obtain ⟨T,h⟩ := late_ratio pn inj (4*m+4)
  obtain ⟨U,f⟩ := high_cores pn inj (B+m+1)
  refine ⟨S+T+U,fun d hd => ?_⟩
  obtain ⟨t,i,lo,hi,q⟩ := in_window (d := d) pn _ _ _ a (fun r hr => s r (by omega))
  refine ⟨_,lo,hi,fun k x c => ?_⟩
  have g := f _ (by omega) k x c
  have l : B+m+1 ≤ x := g 0
  obtain ⟨u,_,e⟩ := c.read
  have tt := oddSteps_le t n
  obtain ⟨l₁,l₂⟩ := h t (by omega) u x e
  exact ⟨fun r => (show B ≤ B+m+1 by omega).trans (g r),retain q l₁ l₂ (by omega)⟩

/-- It suffices to find a single leading block on which an even
partner always exists for starts whose orbits avoid a finite interval. -/
theorem no_escape_of_head (m B : ℕ) (cover : ∀ x : ℕ, 0 < x →
    (∀ r, B ≤ orbit shortcut r x) → (∃ i, x / 2^i = m) → Saves x 1) :
    NoEscape := by
  intro n pn inj
  obtain ⟨_,a⟩ := head_windows m
  obtain ⟨D,b⟩ := a n pn inj B
  obtain ⟨j,_,_,c⟩ := b D le_rfl
  obtain ⟨k,x,p⟩ := core_exists pn inj j
  exact p.prim (cover x p.prim.pos (c k x p).1 (c k x p).2)

end
end Savings
end ConjectureLab.Collatz
