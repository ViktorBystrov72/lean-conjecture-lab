module

public import ConjectureLab.CollatzSparseMinimumCap
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The congruence at the first two odd runs

When the first odd runs have combined length at least B+1,
the initial integer plus one has a specified residue modulo
2^(B+1+c). The integer c counts the intervening zeros.
A rectangular table suffices to reject all such residues.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

namespace TwoRuns

section

variable {W x y B a b c I n m C L : ℕ}

def inverse (W : ℕ) := ((if W%3=1 then 2 else 1)*W+1)/3

def coefficient (W a : ℕ) := (2*inverse W)^a % W

def residue (W B a c : ℕ) :=
  (coefficient W a*(W+1-2^c)) % 2^(B+1+c)

theorem congruence (w : Piece x a c) (d : 2^b ∣ orbit shortcut (a+c) x + 1)
    (long : B < a+b) (pw : 0 < W) (wide : 2^(B+1+c) ∣ W) (inv : 3*inverse W ≡ 1 [MOD W]) :
    x+1 ≡ coefficient W a*(W+1-2^c) [MOD 2^(B+1+c)] := by
  let y := orbit shortcut (a+c) x
  let M := 2^(B+1+c)
  have mult : M ∣ 2^a*2^c*(y+1) := by
    have e : M ∣ 2^(a+b+c) := pow_dvd_pow 2 (Nat.add_le_add_right long c)
    apply e.trans
    rw [pow_add,pow_add,mul_right_comm (2^a) (2^b)]
    exact Nat.mul_dvd_mul_left _ d
  have v : 2^c ≤ W := (Nat.pow_le_pow_right (by decide) (show c ≤ B+1+c by omega)).trans
    (Nat.le_of_dvd pw wide)
  have raw : 3^a*(x+1) ≡ 2^a*(W+1-2^c) [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (2^a*2^c)
    rw [← w.formula,← mul_add (2^a) (W+1-2^c),Nat.sub_add_cancel (by omega)]
    change 2^a*(2^c*y+1)+2^a*2^c ≡ 2^a*(W+1) [MOD M]
    rw [show 2^a*(2^c*y+1)+2^a*2^c=2^a*2^c*(y+1)+2^a by ring]
    have l : 2^a*2^c*(y+1)+2^a ≡ 2^a [MOD M] := Nat.add_modEq_right_iff.mpr mult
    have r : W+1 ≡ 1 [MOD M] := Nat.add_modEq_right_iff.mpr wide
    exact l.trans (by simpa only [mul_one] using (r.mul_left (2^a)).symm)
  have u : (3*inverse W)^a ≡ 1 [MOD M] := by
    simpa only [one_pow] using (inv.of_dvd wide).pow a
  have e : (2*inverse W)^a ≡ coefficient W a [MOD M] :=
    ((Nat.mod_modEq _ _).symm).of_dvd wide
  have t := raw.mul_left ((inverse W)^a)
  rw [show (inverse W)^a*(3^a*(x+1)) = (3*inverse W)^a*(x+1) by rw [mul_pow]; ring,
    show (inverse W)^a*(2^a*(W+1-2^c)) = (2*inverse W)^a*(W+1-2^c) by rw [mul_pow]; ring] at t
  have h := ((u.mul_right (x+1)).symm.trans t).trans (e.mul_right (W+1-2^c))
  rwa [one_mul] at h

def through (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && through f i

theorem through_ok {f : ℕ → Bool} {j : ℕ} (passed : through f n=true) (lt : j<n) :
    f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through,Bool.and_eq_true] at passed
    rcases (Nat.lt_succ_iff.mp lt).lt_or_eq with le|rfl
    · exact ih passed.2 le
    exact passed.1

def check (n m C L B : ℕ) : Bool :=
  let W := 2^(B+1+C)
  decide (n ≤ B ∧ 317*n < 200*m+198*(C+1) ∧ (3*inverse W)%W=1%W) &&
    through (fun a => through (fun u =>
      let R := residue W B a (u+1)
      decide (R ≤ L ∨ 2^n < R)) C) (n+1)

theorem sound (large : 200 ≤ x) (bound : 2^m ≤ x) (low : L ≤ x)
    (small : x < 2^n) (test : check n m C L B=true) : TwoLimit x B := by
  intro a c b w zeros up d
  let W := 2^(B+1+C)
  unfold check at test
  dsimp only at test
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨bn,cap,inv⟩,pass⟩ := test
  obtain ⟨an,len⟩ := w.first_zeros (by omega) zeros (large.trans up) small (bound.trans up)
  have cc : c ≤ C := by omega
  have wide : 2^(B+1+c) ∣ W := pow_dvd_pow 2 (by omega)
  by_contra! long
  have u := congruence w d long (Nat.two_pow_pos _) wide inv
  have h : x+1 < 2^(B+1+c) := (show x+1 ≤ 2^n from small).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have eq : residue W B a c = x+1 := by
    rw [residue]
    exact Nat.mod_eq_of_modEq u.symm h
  have v1 := through_ok (j:=a) (n:=n+1) pass (Nat.lt_succ_of_le an)
  have v := through_ok (j:=c-1) (n:=C) v1 (by omega)
  rw [Nat.sub_add_cancel zeros,decide_eq_true_eq,eq] at v
  omega

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
