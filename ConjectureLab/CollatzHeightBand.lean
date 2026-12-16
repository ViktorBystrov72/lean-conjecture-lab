module

public import ConjectureLab.CollatzHeightRun
public import ConjectureLab.CollatzHeightCodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An injective code for the start of a narrow window

Use the smallest odd value in the window as the anchor. The differences
of division counts on each side lie in the coordinate intervals of the
code. The positions recover the first 77 binary digits of the start.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Narrow

variable {Y T Z U : ℕ → ℕ} {i j m a : ℕ} {c : Code}

/-- The first fifty odd inputs lie in [m, 3.1 m]. -/
def Band (m : ℕ) (Y : ℕ → ℕ) : Prop :=
  ∀ i < 50, m ≤ Y i ∧ 10*Y i ≤ 31*m

theorem Run.pair (r : Run Y T) (h : Band m Y) (p : 2^71 ≤ m) (u : i ≤ j) (v : j < 50) :
    3^(j-i)*Y i ≤ 2^(T j-T i)*Y j ∧
    10^12*2^(T j-T i)*Y j ≤ (10^12+1)*3^(j-i)*Y i := by
  have s := (r.shift i).window (n:=j-i) (by omega) (fun t ht => p.trans (h _ (by omega)).1)
  simp only [add_zero,Nat.add_sub_of_le u] at s
  refine ⟨s.1,?_⟩
  have a : 10^15+(j-i) ≤ 10^15+1000 := by omega
  linarith only [s.2,Nat.mul_le_mul_right (3^(j-i)*Y i) a]

def divisionDistance (T : ℕ → ℕ) (a i : ℕ) : ℕ :=
  if i < a then T a-T i else T i-T a

def Fits (T : ℕ → ℕ) (c : Code) : Prop :=
  ∀ i : Fin 50, divisionDistance T c.1 i = lower c.1 i + (c.2 i).val

private theorem interval (r : Run Y T) (h : Band m Y) (p : 2^71 ≤ m) (v : a < 50)
    (l : i < 50) (e : Y a ≤ Y i) :
    lower a i ≤ divisionDistance T a i ∧ divisionDistance T a i ≤ upper a i := by
  have d : 10*Y i ≤ 31*Y a := by have := h i l; have := h a v; omega
  have y : 0 < Y a := by have := h a v; omega
  rcases lt_trichotomy i a with t|t|t
  · rw [divisionDistance,ite_eq_left t]
    obtain ⟨f,g⟩ := r.pair h p t.le v
    apply left t v
    · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ e).trans f) y
    apply Nat.le_of_mul_le_mul_right _ y
    linarith only [g,Nat.mul_le_mul_left ((10^12+1)*3^(a-i)) d]
  · subst i
    simp [divisionDistance,lower,upper]
  rw [divisionDistance,ite_eq_right (not_lt.mpr t.le)]
  obtain ⟨f,g⟩ := r.pair h p t.le l
  apply right t l (Nat.sub_pos_of_lt (r.inc t))
  · apply Nat.le_of_mul_le_mul_right _ y
    linarith only [f,Nat.mul_le_mul_left (2^(T i-T a)) d]
  apply Nat.le_of_mul_le_mul_right _ y
  linarith only [g,Nat.mul_le_mul_left (10^12*2^(T i-T a)) e]

theorem Run.encode (r : Run Y T) (h : Band m Y) (p : 2^71 ≤ m) : ∃ c : Code, Fits T c := by
  obtain ⟨a,v,b⟩ := exists_min_image (range 50) Y ⟨0,by simp⟩
  have z (i : Fin 50) := interval r h p (mem_range.mp v) i.isLt (b i (mem_range.mpr i.isLt))
  let c : Code := ⟨⟨a,mem_range.mp v⟩,fun i =>
    ⟨divisionDistance T a i - lower a i,by
      change divisionDistance T a i - lower a i < width a i
      unfold width
      have := z i
      omega⟩⟩
  exact ⟨c,fun i => (Nat.add_sub_of_le (z i).1).symm⟩

private theorem equal_times (r : Run Y T) (s : Run Z U) (b : Fits T c) (d : Fits U c)
    (l : i < 50) : T i = U i := by
  have same (i : ℕ) (q : i < 50) : divisionDistance T c.1 i = divisionDistance U c.1 i :=
    (b ⟨i,q⟩).trans (d ⟨i,q⟩).symm
  have a := same 0 (by decide)
  have f := same i l
  unfold divisionDistance at a f
  rw [r.zero,s.zero] at a
  have eq : T c.1 = U c.1 := by
    split at a
    · omega
    rename_i h
    rw [show c.1.val=0 by omega,r.zero,s.zero]
  split at f
  · rename_i h
    have := r.inc h
    have := s.inc h
    omega
  rename_i h
  have := r.inc.monotone (le_of_not_gt h)
  have := s.inc.monotone (le_of_not_gt h)
  omega

/-- Equal coordinates force the same low binary digits. -/
private theorem binary (r : Run Y T) (s : Run Z U) (b : Fits T c) (d : Fits U c) :
    Y 0 ≡ Z 0 [MOD 2^(T 49)] := by
  have e (n : ℕ) (l : n < 50) :
      2^(T n)*Y n + 3^n*Z 0 = 2^(T n)*Z n + 3^n*Y 0 := by
    induction n with
    | zero => simp [r.zero,Nat.add_comm]
    | succ n ih =>
      have x := r.edge n
      have z := s.edge n
      rw [← equal_times r s b d l,← equal_times r s b d (by omega : n < 50)] at z
      have w : T n ≤ T (n+1) := r.inc.monotone (Nat.le_succ _)
      have y := congrArg (fun t => 2^(T n)*t) x
      have u := congrArg (fun t => 2^(T n)*t) z

      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le w] at y u
      rw [pow_succ]
      linarith only [y,u,ih (by omega)]
  have f := congrArg (fun t => t % 2^(T 49)) (e 49 (by decide))

  rw [Nat.mul_add_mod,Nat.mul_add_mod] at f
  exact (Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 2 3 by decide).pow (T 49) 49)
    (show 3^49*Y 0 ≡ 3^49*Z 0 [MOD 2^(T 49)] from f.symm))

theorem Run.decode (r : Run Y T) (s : Run Z U) (b : Fits T c) (d : Fits U c)
    (h : Band m Y) (g : Band m Z) (p : 2^71 ≤ m) (w : m < 2^75) : Y 0 = Z 0 := by
  have e := (r.pair h p (i:=0) (j:=49) (by decide) (by decide)).1
  rw [r.zero,Nat.sub_zero,Nat.sub_zero] at e
  have t : 77 ≤ T 49 := by
    by_contra! a
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : T 49 ≤ 76)
    have z := e.trans (Nat.mul_le_mul_right (Y 49) v)
    have := h 49 (by decide)
    have := h 0 (by decide)
    norm_num at z
    omega
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) t
  have f := binary r s b d
  have := h 0 (by decide)
  have := g 0 (by decide)
  unfold Nat.ModEq at f
  rwa [Nat.mod_eq_of_lt (by omega : Y 0 < 2^(T 49)),Nat.mod_eq_of_lt (by omega : Z 0 < 2^(T 49))] at f

end ConjectureLab.Collatz.Returns
