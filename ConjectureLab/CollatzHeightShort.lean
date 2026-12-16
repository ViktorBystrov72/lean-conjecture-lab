module

public import ConjectureLab.CollatzHeightRun
public import ConjectureLab.CollatzHeightPaths
public import ConjectureLab.CollatzReturnObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short transitions inside four times a verified floor

Any occurrence of at least three divisions would give the odd input
a smaller partner below the floor. On forty-eight consecutive odd
inputs we can therefore use the two-state path count.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Paths

variable {Y T : ℕ → ℕ} {m R a i j t : ℕ}

def Inside (m R : ℕ) (Y : ℕ → ℕ) :=
  ∀ i < 48, m ≤ Y i ∧ 10*Y i ≤ R*m

def Quick (T : ℕ → ℕ) := ∀ i < 47, T (i+1) ≤ T i+2

theorem Verified.quick (v : Verified m) (r : Run Y T) (b : ¬ReachesOne step (Y 0))
    (f : Inside m 40 Y) : Quick T := by
  intro i l
  have g := (later (by have := r.odd 0; omega) b (T i+i)).2
  rw [(r.follow i).1] at g
  have z := v.long_gap g (by have := f i (by omega); omega)
  by_contra! h
  have d : 8 ∣ 3*Y i+1 := by
    rw [r.edge]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 3 ≤ T (i+1)-T i)) _
  omega

namespace Paths

private theorem table : ∀ j : Fin 47, ∀ l : Bool,
    let n := j.val+1
    let s := base l n
    let d := if l then 1 else 4
    let u := if l then 4 else 1
    (s = 0 ∨ d*2^(s-1) < 3^n) ∧
      (10^12+1)*u*3^n < 10^12*2^(s+2) := by decide +kernel

theorem bounds {L : Bool} (v : R ≤ 40) (l : i < 47) (p : 0 < t)
    (h : allowed L R (i+1) t = true) :
    t = base L (i+1) ∨ t = base L (i+1)+1 := by
  have b := table ⟨i,l⟩ L
  have x : base L (i+1) ≤ t := by
    by_contra! g
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ base L (i+1)-1)
    cases L <;> simp only [allowed,Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq] at h
    · simp only [Bool.false_eq_true,ite_false] at b
      have z := b.1.resolve_left (by omega)
      linarith only [h.1,z,a,Nat.mul_le_mul_right (2^t) v]
    simp only [ite_true] at b
    have z := b.1.resolve_left (by omega)
    linarith only [h.1,z,a]
  have y : t < base L (i+1)+2 := by
    by_contra! g
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) g
    cases L <;> simp only [allowed,Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq] at h
    · simp only [Bool.false_eq_true,ite_false] at b
      linarith only [h.2,b.2,a]
    simp only [ite_true] at b
    linarith only [h.2,b.2,a,Nat.mul_le_mul_right (3^(i+1)) v]
  omega

theorem legal {D : ℕ → ℕ} {L : Bool} {n : ℕ} (v : R ≤ 40) (u : n < 48)
    (e : D 0 = 0)
    (f : ∀ i < n, (D (i+1) = D i+1 ∨ D (i+1) = D i+2) ∧
      allowed L R (i+1) (D (i+1)) = true) : Legal L R D n := by
  refine ⟨e,?_,fun i l => by simpa [link] using (f i l).1,fun i l => (f i l).2⟩
  intro i h
  cases i with
  | zero => exact Or.inl (by simp [base,e])
  | succ i =>
    obtain ⟨s,b⟩ := f i (by omega)
    exact bounds v (by omega) (by omega) b

def back (T : ℕ → ℕ) (a i : ℕ) := T a-T (a-i)
def forth (T : ℕ → ℕ) (a i : ℕ) := T (a+i)-T a

def Fits (T : ℕ → ℕ) (c : Code R) : Prop :=
  let i := c.1.val
  Legal true R (back T i) i ∧ Legal false R (forth T i) (47-i) ∧
  label true R (back T i) i = c.2.1.val ∧
  label false R (forth T i) (47-i) = c.2.2.val

end Paths

private theorem partial_bounds (r : Run Y T) (p : 2^71 ≤ m)
    (h : Inside m R Y) (u : i ≤ j) (v : j < 48) :
    3^(j-i)*Y i ≤ 2^(T j-T i)*Y j ∧
    10^12*2^(T j-T i)*Y j ≤ (10^12+1)*3^(j-i)*Y i := by
  have s := (r.shift i).window (n:=j-i) (by omega) (fun t ht => p.trans (h _ (by omega)).1)
  simp only [add_zero,Nat.add_sub_of_le u] at s
  refine ⟨s.1,?_⟩
  have a : 10^15+(j-i) ≤ 10^15+1000 := by omega
  linarith only [s.2,Nat.mul_le_mul_right (3^(j-i)*Y i) a]

theorem Run.code (r : Run Y T) (q : Quick T) (p : 2^71 ≤ m) (v : R ≤ 40)
    (h : Inside m R Y) : ∃ c : Paths.Code R, Paths.Fits T c := by
  obtain ⟨a,l,b⟩ := exists_min_image (range 48) Y ⟨0,by simp⟩
  have u := mem_range.mp l
  have low := (h a u).1
  have y : 0 < Y a := by omega
  have d (j : ℕ) (s : j < 48) : 10*Y j ≤ R*Y a :=
    (h j s).2.trans (Nat.mul_le_mul_left _ low)
  have left : Legal true R (back T a) a := by
    apply legal v u (by simp [back])
    intro i fi
    let j := a-(i+1)
    have j₁ : j < a := by unfold j; omega
    have j₂ : a-i=j+1 := by unfold j; omega
    have j₃ : a-j=i+1 := by unfold j; omega
    have c := r.inc.monotone (by omega : j+1 ≤ a)
    have g : T j < T (j+1) := r.inc (by omega)
    have z := q j (by omega)
    change (_ ∨ _) ∧ allowed true R (i+1) (T a-T j) = true
    constructor
    · unfold back
      rw [j₂]
      change T a-T j = _ ∨ T a-T j = _
      omega
    obtain ⟨f,k⟩ := partial_bounds r p h j₁.le u
    rw [j₃] at f k
    simp only [allowed,ite_true,decide_eq_true_eq]
    constructor
    · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _
        (b j (mem_range.mpr (by omega)))).trans f) y
    apply Nat.le_of_mul_le_mul_right _ y
    linarith only [k,Nat.mul_le_mul_left ((10^12+1)*3^(i+1)) (d j (by omega))]
  have right : Legal false R (forth T a) (47-a) := by
    apply legal v (by omega) (by simp [forth])
    intro i fi
    have c := r.inc.monotone (Nat.le_add_right a i)
    have g : T (a+i) < T (a+i+1) := r.inc (by omega)
    have z := q (a+i) (by omega)
    unfold forth
    rw [← Nat.add_assoc]
    constructor
    · omega
    obtain ⟨f,k⟩ := partial_bounds r p h (by omega : a ≤ a+i+1) (by omega)
    rw [show a+i+1-a=i+1 by omega] at f k
    simp only [allowed,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    constructor
    · apply Nat.le_of_mul_le_mul_right _ y
      linarith only [f,Nat.mul_le_mul_left (2^(T (a+i+1)-T a)) (d (a+i+1) (by omega))]
    apply Nat.le_of_mul_le_mul_right _ y
    linarith only [k,Nat.mul_le_mul_left (10^12*2^(T (a+i+1)-T a))
      (b (a+i+1) (mem_range.mpr (by omega)))]
  exact ⟨⟨⟨a,u⟩,⟨_,left.bound⟩,⟨_,right.bound⟩⟩,left,right,rfl,rfl⟩

end ConjectureLab.Collatz.Returns
