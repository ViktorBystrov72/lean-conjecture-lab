module

public import ConjectureLab.CollatzArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.ModEq

/-!
# Allowing a free deletion of the low binary digit

At an odd input allow either the usual shortcut or a rounded-down
halving. At an even input there is still only a halving. A sequence of
choices has an affine offset, which can now be negative. We will count
affine maps instead of counting every description of the same map.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices

def Allowed (x y : ℕ) : Prop :=
  y = x / 2 ∨ (x % 2 = 1 ∧ y = (3*x+1) / 2)

def Walk : ℕ → ℕ → ℕ → Prop
  | 0, x, y => x = y
  | t+1, x, y => ∃ z, Allowed x z ∧ Walk t z y

theorem shortcut_allowed (x : ℕ) : Allowed x (shortcut x) := by
  unfold Allowed shortcut
  split <;> omega

theorem usual (t n : ℕ) : Walk t n (orbit shortcut t n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => exact ⟨_, shortcut_allowed n, ih _⟩

theorem Walk.append {n m y s t : ℕ} (first : Walk s n m) (last : Walk t m y) :
    Walk (s+t) n y := by
  induction s generalizing n with
  | zero => rw [Walk] at first; rwa [Nat.zero_add, first]
  | succ s ih =>
    obtain ⟨z, step, rest⟩ := first
    rw [Nat.succ_add]
    exact ⟨z, step, ih rest⟩

/-- The three affine letters are even, odd with deletion, odd with rise. -/
inductive Letter where
  | e | d | u
  deriving DecidableEq, Repr

open Letter

def bit : Letter → ℕ
  | u => 1
  | _ => 0

def digit : Letter → ℤ
  | e => 0
  | d => -1
  | u => 1

def rises : List Letter → ℕ
  | [] => 0
  | a :: w => bit a + rises w

def offset : List Letter → ℤ
  | [] => 0
  | a :: w => 3 ^ rises w * digit a + 2 * offset w

def Maps (w : List Letter) (x y : ℕ) : Prop :=
  (2 : ℤ) ^ w.length * y = 3 ^ rises w * x + offset w

def SameMap (w v : List Letter) : Prop :=
  w.length = v.length ∧ rises w = rises v ∧ offset w = offset v

instance (w v : List Letter) : Decidable (SameMap w v) := by
  unfold SameMap
  infer_instance

theorem SameMap.transfer {w v : List Letter} {x y : ℕ}
    (eq : SameMap w v) (h : Maps w x y) : Maps v x y := by
  unfold Maps at *
  rwa [eq.1, eq.2.1, eq.2.2] at h

theorem rises_append (p q : List Letter) :
    rises (p ++ q) = rises p + rises q := by
  induction p with
  | nil => simp [rises]
  | cons a p ih => simp [rises, ih, Nat.add_assoc]

theorem offset_append (p q : List Letter) : offset (p ++ q) =
    3 ^ rises q * offset p + 2 ^ p.length * offset q := by
  induction p with
  | nil => simp [offset]
  | cons a p ih =>
    simp only [List.cons_append, offset, ih, rises_append, pow_add, List.length_cons, pow_succ]
    ring

theorem SameMap.context {w v : List Letter} (eq : SameMap w v) (p q : List Letter) :
    SameMap (p ++ (w ++ q)) (p ++ (v ++ q)) := by
  simp only [SameMap, List.length_append, rises_append, offset_append, eq.1, eq.2.1, eq.2.2,
    and_self]

theorem Allowed.letter {x y : ℕ} (h : Allowed x y) :
    ∃ a : Letter, (2 : ℤ) * y = 3 ^ bit a * x + digit a ∧ y < 3 ^ bit a * (x/2+1) := by
  rcases h with rfl | ⟨_, rfl⟩
  · by_cases hx : x % 2 = 0
    · exact ⟨e, by simp [bit, digit]; omega, by simp [bit]⟩
    · exact ⟨d, by simp [bit, digit]; omega, by simp [bit]⟩
  · exact ⟨u, by simp [bit, digit]; omega, by simp [bit]; omega⟩

theorem Maps.prepend {w : List Letter} {x y z : ℕ} {a : Letter}
    (eq : (2 : ℤ) * z = 3 ^ bit a * x + digit a) (h : Maps w z y) :
    Maps (a :: w) x y := by
  unfold Maps at *
  rw [List.length_cons, pow_succ', mul_assoc, h, rises, pow_add, offset]
  linear_combination (3 : ℤ) ^ rises w * eq

/-- Encoding also retains a sharp size bound at a complete binary block. -/
theorem Walk.encode {t x y : ℕ} (h : Walk t x y) :
    ∃ w : List Letter, w.length = t ∧ Maps w x y ∧
      ∀ q : ℕ, x < 2 ^ t * q → y < 3 ^ rises w * q := by
  induction t generalizing x with
  | zero =>
    rw [Walk] at h
    exact ⟨[], rfl, by simp [Maps, offset, rises, h], by simp [h, rises]⟩
  | succ t ih =>
    obtain ⟨z, step, tail⟩ := h
    obtain ⟨a, ha, le⟩ := step.letter
    obtain ⟨w, len, eq, bound⟩ := ih tail
    refine ⟨a :: w, by simp [len], eq.prepend ha, fun q small => ?_⟩
    rw [pow_succ', mul_assoc] at small
    have l := le.trans_le (Nat.mul_le_mul_left _ (show x/2+1 ≤ 2^t*q by omega))
    rw [rises, pow_add, mul_comm (3 ^ bit a), mul_assoc]
    apply bound
    rwa [mul_left_comm]


/-- Even if distinct descriptions are allowed, one affine map is legal
on at most one residue class at its binary precision. -/
theorem Maps.residue {w : List Letter} {x y x' y' : ℕ}
    (h : Maps w x y) (h' : Maps w x' y') : x ≡ x' [MOD 2 ^ w.length] := by
  have cop : Nat.Coprime (2 ^ w.length) (3 ^ rises w) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime cop
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(y' : ℤ) - y, ?_⟩
  rw [mul_sub]
  push_cast
  rw [show (2 : ℤ) ^ w.length * y' = _ from h', show (2 : ℤ) ^ w.length * y = _ from h]
  ring

/-- Base-three code, with the most significant digit first. -/
def ordinal : Letter → ℕ
  | e => 0
  | d => 1
  | u => 2

def rank : List Letter → ℕ
  | [] => 0
  | a :: w => ordinal a * 3 ^ w.length + rank w

theorem rank_append (p q : List Letter) :
    rank (p ++ q) = rank p * 3 ^ q.length + rank q := by
  induction p with
  | nil => simp [rank]
  | cons a p ih =>
    simp only [List.cons_append, rank, List.length_append, pow_add, ih]
    ring

def Reduces (w v : List Letter) : Prop := SameMap w v ∧ rank v < rank w

instance (w v : List Letter) : Decidable (Reduces w v) := by
  unfold Reduces
  infer_instance

theorem Reduces.context {w v : List Letter} (h : Reduces w v) (p q : List Letter) :
    Reduces (p ++ (w ++ q)) (p ++ (v ++ q)) := by
  refine ⟨h.1.context p q, ?_⟩
  simp only [rank_append, List.length_append, h.1.1]
  exact Nat.add_lt_add_left (Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_right h.2 (Nat.pow_pos (by decide))) _) _

def Minimal (w : List Letter) : Prop := ∀ v, ¬Reduces w v

theorem minimal_exists (w : List Letter) :
    ∃ v, SameMap w v ∧ Minimal v := by
  classical
  have h : ∃ i : ℕ, ∃ v, SameMap w v ∧ rank v = i :=
    ⟨rank w, w, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨v, eq, ord⟩ := Nat.find_spec h
  refine ⟨v, eq, fun z red => ?_⟩
  have t : SameMap w z := ⟨eq.1.trans red.1.1, eq.2.1.trans red.1.2.1,
    eq.2.2.trans red.1.2.2⟩
  exact (not_lt_of_ge (Nat.find_min' h ⟨z, t, rfl⟩)) (ord ▸ red.2)

end Choices
end ConjectureLab.Collatz
