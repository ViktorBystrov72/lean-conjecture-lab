module

public import ConjectureLab.CollatzExcursionResidues
public import ConjectureLab.CollatzOctaveLists
import Mathlib.Tactic.Ring

/-!
# Clipping a division prefix to a fixed width

The translation in the binary congruence is constant on an excess
profile. The modulus may grow at the last position. The translated
sources are then covered by exactly the allowed list of terminal lifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

open Finset Octave

variable {M T U : ℕ → ℕ} {k b i x : ℕ}

structure Schedule (M : ℕ → ℕ) (k b : ℕ) : Prop where
  base : M 0 ≤ k
  step : ∀ i < b, M i+1 ≤ M (i+1) ∧ M (i+1) ≤ M i+2

def under (M T : ℕ → ℕ) (b : ℕ) : Prop :=
  prefixWord T b ∧ ∀ i ≤ b, T i ≤ M i

def excess (M T : ℕ → ℕ) (k i : ℕ) := M i - T i - k

def clipped (M T : ℕ → ℕ) (k i : ℕ) := T i + excess M T k i

def shape (M T : ℕ → ℕ) (k b : ℕ) := slice (excess M T k) 1 b

theorem zero_excess (a : Schedule M k b) (T : ℕ → ℕ) : excess M T k 0 = 0 := by
  have := a.base
  unfold excess
  omega

theorem legal (a : Schedule M k b) (v : under M T b) :
    under M (clipped M T k) b ∧ ∀ i ≤ b, M i ≤ clipped M T k i + k := by
  refine ⟨⟨⟨by rw [clipped,zero_excess a,v.1.1,add_zero],?_⟩,?_⟩,?_⟩
  · intro i h
    have := (a.step i h).1
    have := v.1.2 i h
    unfold clipped excess
    omega
  · intro i h
    have := v.2 i h
    unfold clipped excess
    omega
  intro i _
  unfold clipped excess
  omega

theorem permitted (a : Schedule M k b) (u : i ≤ b) :
    (∀ r ∈ slice (permit M) 0 i, r ≤ 1) ∧ (slice (permit M) 0 i).sum + M 0 + i = M i := by
  have f (s l : ℕ) (h : s+l ≤ b) :
      (∀ r ∈ slice (permit M) s l, r ≤ 1) ∧
      (slice (permit M) s l).sum + M s + l = M (s+l) := by
    induction l generalizing s with
    | zero => simp [slice]
    | succ l ih =>
      obtain ⟨p,q⟩ := ih (s+1) (by omega)
      obtain ⟨v,w⟩ := a.step s (by omega)
      rw [slice,List.sum_cons,show s+(l+1)=s+1+l by omega]
      constructor
      · intro r hr
        rcases List.mem_cons.mp hr with e|e
        · rw [e,permit]; omega
        exact p r e
      rw [permit]
      omega
  simpa only [zero_add] using f 0 i (by omega)

theorem shape_legal (a : Schedule M k b) (v : under M T b) :
    shape M T k b ∈ profiles 0 (slice (permit M) 0 b) ∧
    terminal 0 (shape M T k b) = excess M T k b := by
  have f (s l : ℕ) (h : s+l ≤ b) :
      slice (excess M T k) (s+1) l ∈ profiles (excess M T k s) (slice (permit M) s l) ∧
      terminal (excess M T k s) (slice (excess M T k) (s+1) l) = excess M T k (s+l) := by
    induction l generalizing s with
    | zero => simp [slice,profiles,terminal]
    | succ l ih =>
      obtain ⟨p,q⟩ := ih (s+1) (by omega)
      have t := v.1.2 s (by omega)
      have z := a.step s (by omega)
      rw [slice,slice,mem_profiles,terminal,show s+(l+1)=s+1+l by omega]
      refine ⟨⟨?_,p⟩,q⟩
      unfold excess permit
      omega
  simpa only [zero_excess a,zero_add,shape] using f 0 b (by omega)

theorem same_excess (a : Schedule M k b) (p : shape M T k b = shape M U k b)
    (h : i ≤ b) : excess M T k i = excess M U k i := by
  cases i with
  | zero => rw [zero_excess a,zero_excess a]
  | succ i =>
    have t := slice_eq.mp p i (by omega)
    rwa [Nat.add_comm 1] at t

private theorem same_shift (a : Schedule M k b) (p : shape M T k b = shape M U k b)
    (h : i ≤ b) :
    offset (clipped M T k) i + offset U i = offset T i + offset (clipped M U k) i := by
  have l (j : ℕ) (q : j ≤ b) :
      2^clipped M T k j + 2^U j = 2^T j + 2^clipped M U k j := by
    have z := same_excess a p q
    unfold clipped
    by_cases f : excess M T k j = 0
    · rw [← z,f,add_zero,add_zero]
    have d : T j = U j := by unfold excess at z f; omega
    rw [d,z]
    exact Nat.add_comm _ _
  induction i with
  | zero => exact l _ h
  | succ i ih =>
    have t := ih (by omega)
    have d := l (i+1) h
    rw [offset,offset,offset,offset]
    omega

private theorem offset_le (M T : ℕ → ℕ) (k b : ℕ) :
    offset T b ≤ offset (clipped M T k) b := by
  induction b with
  | zero | succ =>
    rw [offset,offset]
    first
    | exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    | exact Nat.add_le_add (Nat.mul_le_mul_left _ (by assumption))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem translate (a : Schedule M k b) (T : ℕ → ℕ) :
    ∃ v, ∀ U, under M U b → shape M T k b = shape M U k b →
    ∀ x, cylinder U b x →
      ∃ j < 2^excess M T k b, cylinder (clipped M U k) b (x+(v+j*2^(T b+1))) := by
  obtain ⟨D,z⟩ := Nat.exists_eq_add_of_le (offset_le M T k b)
  obtain ⟨v,_,d⟩ := solve b D (M b+1)
  refine ⟨v,?_⟩
  intro U u p x w
  have e : offset (clipped M U k) b = offset U b+D := by
    have t := same_shift a p le_rfl
    omega
  have h : 2^(U b+1) ∣ 3^(b+1)*(x+v)+offset (clipped M U k) b := by
    rw [e,show 3^(b+1)*(x+v)+(offset U b+D) = (3^(b+1)*x+offset U b)+(3^(b+1)*v+D) by ring]
    exact Nat.dvd_add w ((Nat.pow_dvd_pow 2 (Nat.succ_le_succ (u.2 b le_rfl))).trans d)
  obtain ⟨q,hq⟩ := h
  obtain ⟨j,t⟩ := solve b q (excess M T k b)
  refine ⟨j,t.1,?_⟩
  have last := same_excess a p le_rfl
  have j₀ : j*2^(T b+1) = j*2^(U b+1) := by
    by_cases l : excess M T k b = 0
    · have y := t.1
      rw [l,pow_zero] at y
      rw [show j=0 by omega,zero_mul,zero_mul]
    have y : T b = U b := by unfold excess at l last; omega
    rw [y]
  rw [cylinder,j₀,clipped,← last,
    show U b+excess M T k b+1=U b+1+excess M T k b by omega,pow_add]
  rw [show 3^(b+1)*(x+(v+j*2^(U b+1)))+offset (clipped M U k) b =
      2^(U b+1)*(3^(b+1)*j)+(3^(b+1)*(x+v)+offset (clipped M U k) b) by ring,
    hq,← mul_add]
  exact Nat.mul_dvd_mul_left _ t.2

end ConjectureLab.Collatz.Returns.Excursion
