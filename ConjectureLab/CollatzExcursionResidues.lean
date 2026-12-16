module

public import ConjectureLab.CollatzHeightRun
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Odd division prefixes as a single binary congruence

The final odd position is included in the numerator, so the last
bit as well as all earlier bits is certified by the same condition.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

variable {Y T U : ℕ → ℕ} {i b x s : ℕ}

def offset (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2^T 0
  | j+1 => 3*offset T j + 2^T (j+1)

def cylinder (T : ℕ → ℕ) (b x : ℕ) : Prop :=
  2^(T b+1) ∣ 3^(b+1)*x+offset T b

def prefixWord (T : ℕ → ℕ) (b : ℕ) : Prop :=
  T 0 = 0 ∧ ∀ i < b, T i < T (i+1)

theorem run_formula (r : Run Y T) (b : ℕ) :
    3^(b+1)*Y 0+offset T b = 2^T b*(3*Y b+1) := by
  induction b with
  | zero => simp [offset,r.zero]
  | succ b ih =>
    have a : 2^T b*(3*Y b+1) = 2^T (b+1)*Y (b+1) := by
      rw [r.edge b,← mul_assoc,← pow_add,Nat.add_sub_of_le (r.inc.monotone (by omega))]
    rw [pow_succ' 3 (b+1),mul_assoc,offset,← add_assoc,← mul_add,ih,a]
    ring

theorem run_cylinder (r : Run Y T) (b : ℕ) : cylinder T b (Y 0) := by
  rw [cylinder,run_formula r,pow_succ]
  have h : 2 ∣ 3*Y b+1 := by have := r.odd b; omega
  exact Nat.mul_dvd_mul_left _ h

theorem cylinder_prev (a : T b < T (b+1)) (u : cylinder T (b+1) x) :
    cylinder T b x := by
  rw [cylinder,pow_succ' 3 (b+1),mul_assoc,offset,← add_assoc,← mul_add] at u
  have l : 2^(T b+1) ∣ 2^T (b+1) := Nat.pow_dvd_pow 2 a
  have e := (l.trans (dvd_mul_right _ 2)).trans
    (by rw [← pow_succ]; exact u :
      2^T (b+1)*2 ∣ 3*(3^(b+1)*x+offset T b)+2^T (b+1))
  exact ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left l).mpr e)

theorem prefix_cylinder (a : prefixWord T b) (u : cylinder T b x)
    (h : i ≤ b) : cylinder T i x := by
  induction b with
  | zero => rwa [show i=0 by omega]
  | succ b ih =>
    rcases h.eq_or_lt with rfl|l
    · exact u
    exact ih ⟨a.1,fun j v => a.2 j (by omega)⟩
      (cylinder_prev (a.2 b (by omega)) u) (by omega)

private theorem exponent_le {i j A : ℕ} (v : 2^(i+1) ∣ A+2^i)
    (u : 2^(j+1) ∣ A+2^j) : j ≤ i := by
  by_contra! e
  have d : 2^(i+1) ∣ 2^j := Nat.pow_dvd_pow 2 e
  have l := (d.trans (Nat.pow_dvd_pow 2 (by omega : j ≤ j+1))).trans u
  have k := (Nat.dvd_add_iff_left d).mpr l
  have b := (Nat.dvd_add_iff_right k).mpr v
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp b
  omega

theorem unique_word (a : prefixWord T b) (u : cylinder T b x)
    (c : prefixWord U b) (v : cylinder U b x) (h : i ≤ b) :
    T i = U i ∧ offset T i = offset U i := by
  induction i with
  | zero => simp [a.1,c.1,offset]
  | succ i ih =>
    have g := (ih (by omega)).2
    have p := prefix_cylinder a u h
    have q := prefix_cylinder c v h
    rw [cylinder,offset,← add_assoc,g] at p
    rw [cylinder,offset,← add_assoc] at q
    have eq := Nat.le_antisymm (exponent_le q p) (exponent_le p q)
    exact ⟨eq,by rw [offset,offset,g,eq]⟩

theorem cylinder_iff (a : prefixWord T b) :
    cylinder T b x ↔ ∃ Z U, Run Z U ∧ Z 0 = x ∧ ∀ i ≤ b, T i = U i := by
  constructor
  · intro u
    have o := prefix_cylinder a u (Nat.zero_le _)
    rw [cylinder,offset,a.1] at o
    norm_num at o
    obtain ⟨Y,U,r,e⟩ := run_exists (x:=x) (by omega)
    have v := run_cylinder r b
    rw [e] at v
    exact ⟨Y,U,r,e,fun _ h =>
      (unique_word a u ⟨r.zero,fun _ _ => r.inc (Nat.lt_succ_self _)⟩ v h).1⟩
  rintro ⟨Z,U,r,rfl,f⟩
  have d (i : ℕ) (h : i ≤ b) : offset T i = offset U i := by
    induction i with
    | zero => rw [offset,offset,f 0 h]
    | succ i ih => rw [offset,offset,f _ h,ih (by omega)]
  rw [cylinder,d b le_rfl,f b le_rfl]
  exact run_cylinder r b

/-- An odd multiplier permits a simultaneous translation through any
prescribed number of binary positions. -/
theorem solve (b C s : ℕ) : ∃ v < 2^s, 2^s ∣ 3^(b+1)*v+C := by
  induction s with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ s ih =>
    obtain ⟨v,h,q,e⟩ := ih
    rw [pow_succ]
    by_cases z : 2 ∣ q
    · refine ⟨v,by omega,?_⟩
      rw [e]
      exact Nat.mul_dvd_mul_left _ z
    have o : 3^(b+1)%2 = 1 := by rw [Nat.pow_mod]; simp
    have k : 2 ∣ q+3^(b+1) := by omega
    refine ⟨v+2^s,by omega,?_⟩
    rw [show 3^(b+1)*(v+2^s)+C = 3^(b+1)*v+C+2^s*3^(b+1) by ring,
      e,← mul_add]
    exact Nat.mul_dvd_mul_left _ k

end ConjectureLab.Collatz.Returns.Excursion
