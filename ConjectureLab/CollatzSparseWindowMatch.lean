module

public import ConjectureLab.CollatzSparseWindowScan
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact pair tests by binary string comparison

Separate the low n bits and the borrow at that cut.
Above the cut the congruence becomes equality of two strings
of low bits. The two possible patterns depend on a but do
not depend on the length c of the zero run.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive
namespace TwoRuns

section

variable {n a b c x y L B k N U V E : ℕ}

theorem trailing_ge (px : 0 < x) : k ≤ trailing x ↔ 2^k ∣ x := by
  obtain ⟨eq,odd⟩ := split_spec px
  constructor
  · intro le
    exact (pow_dvd_pow 2 le).trans ⟨_,eq⟩
  intro div
  by_contra! lt
  have h : 2^trailing x*2 ∣ 2^trailing x*oddPart x := by
    rw [← eq,← pow_succ]
    exact (pow_dvd_pow 2 lt).trans div
  have a : 2 ∣ oddPart x := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) h
  omega

/-- Length of agreement from the least significant end, capped at E. -/
def commonBits (E U V : ℕ) :=
  if U=V then E else min E (trailing (U ^^^ V))

theorem commonBits_spec (le : k ≤ E) :
    k ≤ commonBits E U V ↔ U ≡ V [MOD 2^k] := by
  have eq (x y : ℕ) : x ^^^ y=0 ↔ x=y := by
    constructor
    · intro h
      have v := congrArg (fun z : ℕ => z ^^^ y) h
      simpa [Nat.xor_assoc] using v
    rintro rfl
    simp
  unfold commonBits
  split
  next same => subst V; exact iff_of_true le (Nat.ModEq.refl _)
  next ne =>
    have px : 0 < U ^^^ V := Nat.pos_of_ne_zero (fun h => ne ((eq U V).mp h))
    rw [le_min_iff,and_iff_right le,trailing_ge px,Nat.dvd_iff_mod_eq_zero,
      Nat.xor_mod_two_pow,eq]
    rfl

def initial (n U V : ℕ) :=
  if V%2^n < U%2^n then U%2^n-V%2^n else U%2^n+2^n-V%2^n

def pattern (n U V : ℕ) :=
  if V%2^n < U%2^n then U/2^n else U/2^n-1

theorem initial_range (n U V : ℕ) :
    0 < initial n U V ∧ initial n U V ≤ 2^n := by
  have h := Nat.mod_lt U (Nat.two_pow_pos n)
  have g := Nat.mod_lt V (Nat.two_pow_pos n)
  unfold initial
  split <;> omega

theorem initial_eq (wide : 2^n ≤ U) :
    V%2^n+initial n U V+2^n*pattern n U V=U := by
  have g := Nat.mod_lt V (Nat.two_pow_pos n)
  have h := Nat.mod_add_div U (2^n)
  have low : 1 ≤ U/2^n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa)
  unfold initial pattern
  split
  · omega
  have p := congrArg (fun z => 2^n*z) (Nat.sub_add_cancel low)
  rw [mul_add,mul_one] at p
  omega

theorem match_iff (wide : 2^n ≤ U) (small : x < 2^n) :
    U ≡ V+(x+1) [MOD 2^(n+k)] ↔ initial n U V=x+1 ∧
      pattern n U V ≡ V/2^n [MOD 2^k] := by
  have split : V+(x+1)=V%2^n+(x+1)+2^n*(V/2^n) := by
    linarith only [Nat.mod_add_div V (2^n)]
  have u := initial_eq (V:=V) wide
  have mid : V%2^n+initial n U V ≡ U [MOD 2^n] := by
    simpa only [u] using
      (Nat.add_modEq_left_iff.mpr (dvd_mul_right (2^n) (pattern n U V)) :
        V%2^n+initial n U V+2^n*pattern n U V ≡ V%2^n+initial n U V [MOD 2^n]).symm
  rw [pow_add]
  constructor
  · intro h
    have v := mid.trans (h.of_dvd (dvd_mul_right _ _))
    have w := (Nat.mod_modEq V (2^n)).symm.add_right (x+1)
    have r := Nat.ModEq.add_left_cancel' _ (v.trans w)
    have rng := initial_range n U V
    have t := Nat.ModEq.add_right_cancel' 1
      (show initial n U V-1+1 ≡ x+1 [MOD 2^n] by rwa [Nat.sub_add_cancel rng.1])
    have eq : initial n U V=x+1 := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt small] at t
      omega
    rw [eq] at u
    rw [split,← u] at h
    exact ⟨eq,Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos n).ne'
      (Nat.ModEq.add_left_cancel' _ h)⟩
  rintro ⟨eq,h⟩
  rw [eq] at u
  have v := (h.mul_left' (2^n)).add_left (V%2^n+(x+1))
  rwa [u,← split] at v

/-- The top bit is deliberately set to make subtraction with borrow total. -/
def lifted (n a : ℕ) := let W := 2^(5*n+1)
                       W+seed W a

theorem lifted_large (n a : ℕ) : 2^n ≤ lifted n a := by
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 5*n+1 by omega)).trans
    (Nat.le_add_right _ _)

theorem lifted_spec (n a : ℕ) : lifted n a ≡ coefficient (2^(5*n+1)) a [MOD 2^(5*n+1)] := by
  unfold lifted coefficient
  dsimp only
  rw [Nat.modulus_add_modEq_iff]
  exact (seed_spec _ _).trans (Nat.mod_modEq _ _).symm

theorem lifted_iff (an : a ≤ n) (cc : c ≤ 2*n) (nb : n ≤ B) (bn : B ≤ 3*n)
    (size : x < 2^n) :
    lifted n a ≡ 2^c*lifted n a+(x+1) [MOD 2^(B+1+c)] ↔
      Piece x a c ∧ ∃ b, B < a+b ∧ 2^b ∣ orbit shortcut (a+c) x+1 := by
  let W := 2^(5*n+1)
  let U := lifted n a
  let M := 2^(B+1+c)
  have wide : M ∣ W := pow_dvd_pow 2 (by omega)
  have small : x+1 < M := (show x+1 ≤ 2^n from size).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have coeff := (lifted_spec n a).symm.of_dvd wide
  have h : 2^c ≤ W := Nat.pow_le_pow_right (by decide) (by omega)
  have v : 2^c*U+coefficient W a*(W+1-2^c) ≡ U [MOD M] := by
    refine ((coeff.mul_right _).add_left (2^c*U)).trans ?_
    change 2^c*U+U*(W+1-2^c) ≡ U [MOD M]
    rw [mul_comm (2^c),← mul_add,Nat.add_sub_of_le (by omega)]
    have t : W+1 ≡ 1 [MOD M] := Nat.add_modEq_right_iff.mpr wide
    simpa using t.mul_left U
  rw [← residue_iff (an.trans nb) (Nat.two_pow_pos _) wide (inverse_ok _) small]
  constructor
  · intro saw
    exact Nat.mod_eq_of_modEq (Nat.ModEq.add_left_cancel' (2^c*U) (v.trans saw)) small
  intro yes
  have w : x+1 ≡ coefficient W a*(W+1-2^c) [MOD M] := by
    rw [← yes]
    exact Nat.mod_modEq _ _
  exact ((w.add_left (2^c*U)).trans v).symm

def candidate (n a c : ℕ) :=
  let U := lifted n a
  initial n U (2^c*U)-1

def agreement (n a c : ℕ) :=
  let U := lifted n a
  let V := 2^c*U
  commonBits (4*n+1) (pattern n U V) (V/2^n)

def value (n a c : ℕ) := n+agreement n a c-c

theorem candidate_lt (n a c : ℕ) : candidate n a c < 2^n := by
  unfold candidate
  dsimp only
  have h := initial_range n (lifted n a) (2^c*lifted n a)
  omega

theorem value_iff (an : a ≤ n) (cc : c ≤ 2*n) (nb : n ≤ B) (bn : B ≤ 3*n)
    (size : x < 2^n) :
    candidate n a c=x ∧ B < value n a c ↔
      Piece x a c ∧ ∃ b, B < a+b ∧ 2^b ∣ orbit shortcut (a+c) x+1 := by
  rw [← lifted_iff an cc nb bn size]
  let k := B+1+c-n
  have eq : B+1+c=n+k := by unfold k; omega
  have le : k ≤ 4*n+1 := by unfold k; omega
  rw [eq,match_iff (lifted_large n a) size,← commonBits_spec le]
  unfold candidate value agreement
  dsimp only
  have rng := initial_range n (lifted n a) (2^c*lifted n a)
  omega

def score (L n a c : ℕ) :=
  if L ≤ candidate n a c then value n a c else 0

theorem score_iff (an : a ≤ n) (cc : c ≤ 2*n) (nb : n ≤ B) (bn : B ≤ 3*n) :
    B < score L n a c ↔
      ∃ x, L ≤ x ∧ x < 2^n ∧ Piece x a c ∧
        ∃ b, B < a+b ∧ 2^b ∣ orbit shortcut (a+c) x+1 := by
  constructor
  · intro high
    rw [score] at high
    split at high
    next ok =>
      exact ⟨_,ok,candidate_lt _ _ _,(value_iff an cc nb bn (candidate_lt _ _ _)).mp ⟨rfl,high⟩⟩
    omega
  rintro ⟨x,le,size,h⟩
  obtain ⟨eq,high⟩ := (value_iff an cc nb bn size).mpr h
  rwa [score,ite_eq_left (by omega)]

theorem score_le (low : 0 < L) (an : a ≤ n) (cc : c ≤ 2*n) :
    score L n a c ≤ 3*n := by
  by_contra! bad
  obtain ⟨x,le,size,w,b,long,d⟩ := (score_iff an cc (by omega) le_rfl).mp bad
  exact long.not_ge (dimensions (low.trans_le le) size w d).2.2

/-- On every actual pair whose two odd runs exceed n in total,
the unfiltered entry gives the exact start and the exact total. -/
theorem exact_value (px : 0 < x) (size : x < 2^n)
    (w : Piece x a c) (d : 2^b ∣ orbit shortcut (a+c) x+1)
    (full : ¬ 2^(b+1) ∣ orbit shortcut (a+c) x+1) (long : n < a+b) :
    candidate n a c=x ∧ value n a c=a+b := by
  obtain ⟨an,cc,cap⟩ := dimensions px size w d
  obtain ⟨eq,lo⟩ := (value_iff an cc (B:=a+b-1) (by omega) (by omega) size).mpr
    ⟨w,b,by omega,d⟩
  refine ⟨eq,le_antisymm ?_ (by omega)⟩
  by_contra! high
  obtain ⟨_,u,v,h⟩ := (value_iff an cc long.le cap size).mp ⟨eq,high⟩
  exact full ((pow_dvd_pow 2 (by omega)).trans h)

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
