module

public import ConjectureLab.CollatzSparseGroups
public import ConjectureLab.CollatzSparsePieceScale
import Mathlib.Tactic.Ring

/-!
# From exceptional time scales to an individual bound

The analytic input is a finite set E of exceptional dyadic indices.
The estimate depends on its cardinality alone. Each large increase
crosses one of two thresholds associated to an index in E.
-/

@[expose] public section

namespace ConjectureLab.Collatz.Sparse.TimeScales

open Finset PeriodicJumps

variable {E : Finset ℕ} {A B W V H x k l m g t s r j q D : ℕ}

def passed (E : Finset ℕ) (q W : ℕ) : Finset ℕ :=
  E.filter fun j => q * 2^j ≤ W

def count (E : Finset ℕ) (W : ℕ) : ℕ :=
  (passed E 1 W).card + (passed E 2 W).card

def weight (E : Finset ℕ) (m W : ℕ) : ℕ := 2^(m * count E W)

theorem passed_mono (E : Finset ℕ) (q : ℕ) (le : W ≤ V) :
    passed E q W ⊆ passed E q V := by
  intro j hj
  obtain ⟨mem,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem,h.trans le⟩

theorem passed_lt (mem : j ∈ E) (before : W < q*2^j) (after : q*2^j ≤ V) :
    (passed E q W).card < (passed E q V).card := by
  refine card_lt_card ⟨passed_mono E q (before.le.trans after), ?_⟩
  intro rev
  exact before.not_ge (mem_filter.mp (rev (mem_filter.mpr ⟨mem,after⟩))).2

theorem count_le (E : Finset ℕ) (W : ℕ) : count E W ≤ 2*E.card := by
  rw [two_mul]
  exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

theorem count_mono (E : Finset ℕ) (le : W ≤ V) : count E W ≤ count E V :=
  Nat.add_le_add (card_le_card (passed_mono E 1 le)) (card_le_card (passed_mono E 2 le))

theorem count_lt (mem : Nat.log 2 t ∈ E) (big : W < t) :
    count E W < count E (W+t) := by
  have lo := Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  rw [pow_succ] at hi
  rcases lt_or_ge W (2^Nat.log 2 t) with h|h
  · exact Nat.add_lt_add_of_lt_of_le
      (passed_lt (q:=1) mem (by omega) (by omega))
      (card_le_card (passed_mono E 2 (Nat.le_add_right _ _)))
  exact Nat.add_lt_add_of_le_of_lt
    (card_le_card (passed_mono E 1 (Nat.le_add_right _ _)))
    (passed_lt (q:=2) mem (by omega) (by omega))

theorem weight_mono (E : Finset ℕ) (m : ℕ) (le : W ≤ V) :
    weight E m W ≤ weight E m V :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (count_mono E le))

theorem charge (cap : W+t ≤ 2^m*W) (bad : 4*W < 3*t → Nat.log 2 t ∈ E) :
    3*(W+t)*weight E m W ≤ 7*W*weight E m (W+t) := by
  rcases le_or_gt (3*t) (4*W) with sm|big
  · exact Nat.mul_le_mul (by omega) (weight_mono E m (Nat.le_add_right _ _))
  have gain : 2^m * weight E m W ≤ weight E m (W+t) := by
    unfold weight
    rw [← pow_add, add_comm m, ← Nat.mul_succ m]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (count_lt (bad big) (by omega)))
  calc
    _ ≤ 7*(2^m*W)*weight E m W := Nat.mul_le_mul_right _ (by omega)
    _ = 7*W*(2^m*weight E m W) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ gain

theorem combine {u v w : ℕ} (pv : 0 < v)
    (front : 3*(W+s)*u ≤ 7*W*v)
    (tail : 3^g*(W+s+r)*v ≤ 7^g*(W+s)*w) :
    3^(g+1)*(W+(s+r))*u ≤ 7^(g+1)*W*w := by
  apply Nat.le_of_mul_le_mul_left _ pv
  rw [pow_succ 3, pow_succ 7, ← add_assoc W s r]
  calc
    _ = (3*u)*(3^g*(W+s+r)*v) := by ring
    _ ≤ (3*u)*(7^g*(W+s)*w) := Nat.mul_le_mul_left _ tail
    _ = (7^g*w)*(3*(W+s)*u) := by ring
    _ ≤ (7^g*w)*(7*W*v) := Nat.mul_le_mul_left _ front
    _ = _ := by ring

/-- Only the number of indices is used. The analytic theorem can supply
the same set for all word lengths l with A = 512*m^2*l. -/
def Exceptional (l m A : ℕ) (E : Finset ℕ) : Prop :=
  ∀ ⦃k x t⦄, k ≤ m → 0 < x → Blocks l k x t → ¬Short l x t →
    A ≤ t → x^4 ≤ 2^(3*t) → Nat.log 2 t ∈ E

theorem next_size (hi : x+1 ≤ 2^H) (s : ℕ) :
    orbit shortcut s x + 1 ≤ 2^(H+s) := by
  rw [add_comm H s, pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_left (2^s) hi)
  rw [mul_add,mul_one]
  exact Nat.add_le_add (increase _ _) (Nat.two_pow_pos _)

theorem block_cost (e : Block l x t) (av : ¬Short l x t) (hi : x+1 ≤ 2^H) :
    t ≤ H+2*l := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [add_comm H, pow_add, pow_mul]
  exact (PieceScale.piece_size (piece_of_block e) av).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _) hi)

theorem group_cost (e : Blocks l k x t) (av : ¬Short l x t)
    (hi : x+1 ≤ 2^H) (base : 2*l ≤ B) :
    H+B+t ≤ 2^k*(H+B) := by
  induction e with
  | nil => simp
  | @step k x t s prev next ih =>
    have h := ih (fun a => av (a.extend (Nat.le_add_right _ _))) hi
    have a := block_cost next (fun a => av a.prepend) (next_size hi t)
    rw [pow_succ, mul_right_comm]
    omega

theorem Exceptional.step (f : Exceptional l m A E) (count_le : k ≤ m)
    (px : 0 < x) (e : Blocks l k x t) (av : ¬Short l x t)
    (hi : x+1 ≤ 2^H) (base : 2*l ≤ B) (allow : A ≤ B) :
    3*(H+B+t)*weight E m (H+B) ≤ 7*(H+B)*weight E m (H+B+t) := by
  refine charge ((group_cost e av hi base).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) count_le))) ?_
  intro big
  apply f count_le px e av (by omega)
  have h := Nat.pow_le_pow_left (show x ≤ 2^H by omega) 4
  rw [← pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Exceptional.iterate (f : Exceptional l m A E) (base : 2*l ≤ B) (allow : A ≤ B)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (hi : x+1 ≤ 2^H)
    (e : Blocks l k x t) (av : ¬Short l x t) :
    3^g*(H+B+t)*weight E m (H+B) ≤ 7^g*(H+B)*weight E m (H+B+t) := by
  induction g generalizing k x t H with
  | zero =>
    rw [mul_zero] at size
    obtain rfl := Nat.eq_zero_of_le_zero size
    cases e
    simp
  | succ g ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨j,hj,i,hi',rfl⟩ : ∃ j ≤ m, ∃ i ≤ m*g, k = j+i := by
      exact ⟨min k m,by omega,k-min k m,by omega,by omega⟩
    obtain ⟨s,r,rfl,a,b⟩ := e.split
    have front := f.step hj px a (fun h => av (h.extend (Nat.le_add_right _ _)))
      hi base allow
    have tail := ih hi' (shortcut_positive px s) (next_size hi s) b
      (fun h => av h.prepend)
    rw [add_right_comm H s B] at tail
    rw [← add_assoc (H+B) s r]
    have z := combine (Nat.two_pow_pos _) front tail
    rwa [← add_assoc (H+B) s r] at z

/-- Pointwise group estimate with no dependence on the locations of the scales. -/
theorem Exceptional.estimate (f : Exceptional l m A E) (card : E.card ≤ D)
    (base : 2*l ≤ B) (allow : A ≤ B) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (hi : x+1 ≤ 2^H) (e : Blocks l k x t) (av : ¬Short l x t) :
    3^g*(H+B+t) ≤ 7^g*(H+B)*2^(2*m*D) := by
  have z := f.iterate base allow g size px hi e av
  refine ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans z).trans ?_
  apply Nat.mul_le_mul_left
  unfold weight
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [mul_comm 2 m, mul_assoc]
  exact Nat.mul_le_mul_left _ ((count_le _ _).trans (Nat.mul_le_mul_left _ card))

end ConjectureLab.Collatz.Sparse.TimeScales
