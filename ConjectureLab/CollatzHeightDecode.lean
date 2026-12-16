module

public import ConjectureLab.CollatzHeightShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering an odd start with two path counts

Two different starts with the same division times end at least
2 * 3^47 apart. The ratio of the smaller to the larger trajectory is
nondecreasing. If both traces fit below 4m, the smaller one fits below
2.6m. A second collision there would force a trace below 1.2m.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Paths

variable {Y Z T U : ℕ → ℕ} {R S m : ℕ}

theorem Paths.times (r : Run Y T) (s : Run Z U) {c : Code R}
    (a : Fits T c) (b : Fits U c) : ∀ i ≤ 47, T i = U i := by
  have l := unpack a.1 b.1 (a.2.2.1.trans b.2.2.1.symm)
  have h := unpack a.2.1 b.2.1 (a.2.2.2.trans b.2.2.2.symm)
  let k := c.1.val
  have e : T k = U k := by
    simpa only [back,k,Nat.sub_self,r.zero,s.zero,Nat.sub_zero] using l k le_rfl
  intro i v
  rcases le_total i k with p|p
  · have g := l (k-i) (Nat.sub_le _ _)
    change T k-T (k-(k-i)) = U k-U (k-(k-i)) at g
    rw [Nat.sub_sub_self p] at g
    have := r.inc.monotone p
    have := s.inc.monotone p
    omega
  have g := h (i-k) (Nat.sub_le_sub_right v k)
  change T (k+(i-k))-T k = U (k+(i-k))-U k at g
  rw [Nat.add_sub_of_le p] at g
  have := r.inc.monotone p
  have := s.inc.monotone p
  omega

theorem Run.difference {n : ℕ} (r : Run Y T) (s : Run Z U)
    (e : ∀ i ≤ n, T i = U i) (a : Y 0 < Z 0) :
    ∀ i ≤ n, Y i < Z i ∧ 3^i ∣ Z i-Y i := by
  intro i l
  induction i with
  | zero => exact ⟨a,by simp⟩
  | succ i ih =>
    obtain ⟨b,d⟩ := ih (by omega)
    have h := r.edge i
    rw [e (i+1) l,e i (by omega)] at h
    have f := s.edge i
    have v := Nat.lt_of_mul_lt_mul_left (show
       2^(U (i+1)-U i)*Y (i+1) < 2^(U (i+1)-U i)*Z (i+1) by omega)
    refine ⟨v,?_⟩
    apply ((show Nat.Coprime 3 2 by decide).pow (i+1) (U (i+1)-U i)).dvd_of_dvd_mul_left
    rw [Nat.mul_sub,← h,← f,show 3*Z i+1-(3*Y i+1)=3*(Z i-Y i) by omega,pow_succ']
    exact Nat.mul_dvd_mul_left _ d

private theorem apart (r : Run Y T) (s : Run Z U) (w : m < 2^75)
    (e : ∀ i ≤ 47, T i = U i) (a : Y 0 < Z 0) : 10*Y 47+14*m ≤ 10*Z 47 := by
  obtain ⟨l,k,d⟩ := r.difference s e a 47 le_rfl
  have h : 2 ≤ k := by
    by_contra! e
    have := r.odd 47
    have := s.odd 47
    rcases (show k = 0 ∨ k = 1 by omega) with g|g <;> rw [g] at d <;> norm_num at d <;> omega
  have u := Nat.mul_le_mul_left (3^47) h
  rw [← d] at u
  clear d h
  norm_num at u w
  omega

private theorem shrink (r : Run Y T) (s : Run Z U) (w : m < 2^75)
    (e : ∀ i ≤ 47, T i = U i) (a : Y 0 < Z 0) (v : R = S+14)
    (b : Inside m R Y) (d : Inside m R Z) : Inside m S Y := by
  have u : R*Y 47 ≤ S*Z 47 := by
    have h := apart r s w e a
    have f := (d 47 (by decide)).2
    have g := Nat.mul_le_mul_left R h
    rw [v] at f g ⊢
    linarith only [f,g]
  have j (n : ℕ) (l : n ≤ 47) : R*Y (47-n) ≤ S*Z (47-n) := by
    induction n with
    | zero => exact u
    | succ n ih =>
      let i := 47-(n+1)
      have l₁ : i+1 = 47-n := by unfold i; omega
      have p := ih (by omega)
      rw [← l₁] at p
      have f := Nat.mul_le_mul_left (2^(U (i+1)-U i)) p
      have h := r.edge i
      rw [e (i+1) (by omega),e i (by omega)] at h
      rw [mul_left_comm,← h,mul_left_comm _ S,← s.edge i] at f
      change R*Y i ≤ S*Z i
      linarith only [f,v]
  intro i l
  have g := j (47-i) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self (by omega : i ≤ 47)] at g
  refine ⟨(b i l).1,Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < R)⟩
  linarith only [g,Nat.mul_le_mul_left S (d i l).2]

private theorem impossible (r : Run Y T) (p : 2^71 ≤ m) (h : Inside m 12 Y) : False := by
  obtain ⟨a,b⟩ := h 0 (by decide)
  obtain ⟨c,d⟩ := h 1 (by decide)
  have f : 3*Y 0+1 = 2^(T 1-T 0)*Y 1 := r.edge 0
  have g : T 0 < T 1 := r.inc (Nat.lt_succ_self 0)
  by_cases e : T 1-T 0 = 1
  · rw [e] at f
    omega
  have z := Nat.mul_le_mul_right (Y 1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ T 1-T 0))
  omega

abbrev DoubleCode := Sum (Code 40) (Code 26)

def Encodes (m : ℕ) (Y T : ℕ → ℕ) : DoubleCode → Prop
  | .inl c => Fits T c ∧ ¬Inside m 26 Y
  | .inr c => Fits T c ∧ Inside m 26 Y

theorem Run.double_code (r : Run Y T) (p : 2^71 ≤ m) (q : Quick T)
    (h : Inside m 40 Y) : ∃ c, Encodes m Y T c := by
  by_cases f : Inside m 26 Y
  · obtain ⟨c,b⟩ := r.code q p (by decide : 26 ≤ 40) f
    exact ⟨.inr c,b,f⟩
  obtain ⟨c,b⟩ := r.code q p le_rfl h
  exact ⟨.inl c,b,f⟩

private theorem collision (r : Run Y T) (s : Run Z U) (p : 2^71 ≤ m) (w : m < 2^75)
    {c : DoubleCode} (f : Encodes m Y T c) (g : Encodes m Z U c)
    (b : Inside m 40 Y) (d : Inside m 40 Z) (a : Y 0 < Z 0) : False := by
  cases c with
  | inl c => exact f.2 (shrink r s w (times r s f.1 g.1) a rfl b d)
  | inr c => exact impossible r p (shrink r s w (times r s f.1 g.1) a rfl f.2 g.2)

theorem Run.double_decode (r : Run Y T) (s : Run Z U) (p : 2^71 ≤ m) (w : m < 2^75)
    {c : DoubleCode} (f : Encodes m Y T c) (g : Encodes m Z U c)
    (b : Inside m 40 Y) (d : Inside m 40 Z) : Y 0 = Z 0 := by
  rcases lt_trichotomy (Y 0) (Z 0) with a|a|a
  · exact (collision r s p w f g b d a).elim
  · exact a
  exact (collision s r p w g f d b a).elim

end ConjectureLab.Collatz.Returns
