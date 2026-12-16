module

public import ConjectureLab.CollatzDiagonalWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Splitting the checks and determining the length from the input -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays

variable {P S x y z j h k n m w a b : ℕ}

theorem chain_add :
    chain b a x (n+m) y ↔ ∃ z, chain b a x n z ∧ chain b a z m y := by
  induction m generalizing y with
  | zero => simp [chain]
  | succ m ih =>
    rw [Nat.add_succ, chain]
    constructor
    · rintro ⟨u,v,g⟩
      obtain ⟨z,r,q⟩ := ih.mp v
      exact ⟨z,r,u,q,g⟩
    rintro ⟨z,r,u,q,g⟩
    exact ⟨u,ih.mpr ⟨z,r,q⟩,g⟩

theorem chain_prepend :
    chain b a x (n+1) y ↔ ∃ z, block b a x z ∧ chain b a z n y := by
  rw [Nat.add_comm,chain_add]
  simp [chain]

theorem test_exists (p : 0 < x) :
    test b a x n ↔ ∃ y, chain b a x n y := by simp [recognize p]

theorem test_add (p : 0 < x) :
    test b a x (n+m) ↔ test b a x n ∧ test b a (upper (3^a) (2^b) x n) m := by
  have u : 0 < upper (3^a) (2^b) x n := Nat.succ_pos _
  rw [test_exists p, test_exists u]
  constructor
  · rintro ⟨y,q⟩
    obtain ⟨z,t,d⟩ := chain_add.mp q
    obtain ⟨r,rfl⟩ := (recognize p).mp t
    exact ⟨r,y,d⟩
  rintro ⟨r,y,d⟩
  exact ⟨y,chain_add.mpr ⟨_,(recognize p).mpr ⟨r,rfl⟩,d⟩⟩

theorem upper_shift (p : 0 < P) (s : 0 < S) (q : 0 < x) (j z : ℕ) :
    upper P S (x+S^j*z) j = upper P S x j + P^j*z := by
  obtain ⟨l,h⟩ := upper_bounds p s q j
  apply (upper_iff p s (by positivity : 0 < x+S^j*z)).mpr
  constructor <;> linarith only [l,h]

theorem window_shift (p : 0 < P) (s : 0 < S) (q : 0 < x)
    (h : j < n) (z : ℕ) :
    window P S (x+S^n*z) j = window P S x j := by
  obtain ⟨i,rfl⟩ : ∃ i, n=j+(i+1) := ⟨n-j-1, by omega⟩
  rw [pow_add, mul_assoc, pow_succ' S i]
  have g := upper_shift p s q j (S*S^i*z)
  rw [upper,upper] at g
  have v : P^j * (S*S^i*z) = S * (P^j*S^i*z) := by ring
  rw [v] at g
  have d := Nat.add_right_cancel (g.trans (show _ = _ from
    (by rw [Nat.add_right_comm _ 1 (S*(P^j*S^i*z))])))
  unfold window
  rw [d, Nat.add_mul_mod_self_left]

/-- A positive representative, including for the zero residue. -/
def trim (S x n : ℕ) := (x-1) % S^n + 1

theorem trim_size (s : 0 < S) (x n : ℕ) : trim S x n ≤ S^n :=
  Nat.mod_lt _ (by positivity)

theorem test_trim (p : 0 < x) :
    test b a (trim (2^b) x n) n ↔ test b a x n := by
  have g : x = trim (2^b) x n + (2^b)^n*((x-1)/(2^b)^n) := by
    unfold trim
    have := Nat.mod_add_div (x-1) ((2^b)^n)
    omega
  unfold test
  apply forall_congr' fun j => forall_congr' fun h => ?_
  have v := window_shift (P:=3^a) (S:=2^b) (by positivity) (by positivity)
    (show 0 < trim (2^b) x n from Nat.succ_pos _) h ((x-1)/(2^b)^n)
  rw [← g] at v
  rw [v]

theorem split (p : 0 < x) :
    test b a x (n+m) ↔
      test b a (trim (2^b) x n) n ∧
      test b a (trim (2^b) (upper (3^a) (2^b) x n) m) m := by
  have u : 0 < upper (3^a) (2^b) x n := Nat.succ_pos _
  rw [test_trim p, test_trim u, test_add p]

def level (P S x n : ℕ) : Prop := P^n*x ≤ 4*S^n

theorem level_mono (e : P ≤ S) (v : level P S x n) (h : n ≤ m) : level P S x m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold level at *
  rw [pow_add, pow_add]
  calc
    _ = P^n * x * P^k := by ring
    _ ≤ 4 * S^n * S^k := Nat.mul_le_mul v (Nat.pow_le_pow_left e _)
    _ = _ := by ring

theorem level_before (ratio : 4*P ≤ 3*S)
    (l : 3*S^n < P^n*x) (h : j < n) : ¬level P S x j := by
  intro v
  have r : level P S x (n-1) := level_mono (by omega) v (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold level at r
  rw [Nat.succ_sub_one] at r
  rw [pow_succ, pow_succ] at l
  have g := Nat.mul_le_mul_left P r
  have f := Nat.mul_le_mul_left (S^k) ratio
  linarith only [g,f,l]

theorem level_bound (ratio : 4*P ≤ 3*S) (x : ℕ) : level P S x (3*Nat.clog 2 x) := by
  have h := Nat.pow_le_pow_left ratio 3
  rw [mul_pow, mul_pow] at h
  have g : 2 * P^3 ≤ S^3 := by norm_num at h; omega
  have t := Nat.pow_le_pow_left g (Nat.clog 2 x)
  rw [mul_pow, ← pow_mul, ← pow_mul] at t
  have e := Nat.mul_le_mul_right (P^(3*Nat.clog 2 x)) (Nat.le_pow_clog (by decide : 1 < 2) x)
  unfold level
  rw [Nat.mul_comm]
  omega

theorem success.level_iff (q : success b a x n) (ratio : 4*3^a ≤ 3*2^b) (m : ℕ) :
    level (3^a) (2^b) x m ↔ n ≤ m := by
  constructor
  · intro r
    exact le_of_not_gt fun h => level_before ratio q.2.1 h r
  exact level_mono (by omega) q.2.2

theorem success.size (q : success b a x n) (ratio : 4*3^a ≤ 3*2^b) :
    n ≤ 3*Nat.clog 2 x := (q.level_iff ratio _).mp (level_bound ratio x)

end ConjectureLab.Collatz.Diagonal
