module

public import ConjectureLab.CollatzSparseWindowBits
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scanning two-run coefficients in bounded space

Compute the first coefficient of a slice by modular binary
powering. Adjacent coefficients cost one modular multiplication.
The mask test eliminates the loop over lengths of the zero run.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

namespace TwoRuns

section

variable {n m g C W B x y U a b c i j lo len : ℕ}

def powerMod (x W : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, a =>
      let u := powerMod x W i (a/2)
      let v := (u*u)%W
      if a%2=0 then v else (v*x)%W

theorem powerMod_spec (small : a < 2^i) :
    powerMod x W i a ≡ x^a [MOD W] := by
  induction i generalizing a with
  | zero =>
    rw [pow_zero] at small
    obtain rfl : a=0 := by omega
    rw [powerMod,pow_zero]
  | succ i ih =>
    rw [pow_succ] at small
    have v := ih (a:=a/2) (by omega)
    have z := (Nat.mod_modEq _ _).trans (v.mul v)
    rw [← pow_add] at z
    rw [powerMod]
    split
    next even => rwa [show a/2+a/2=a by omega] at z
    next odd =>
      have h := (Nat.mod_modEq _ _).trans (z.mul_right x)
      rwa [← pow_succ,show a/2+a/2+1=a by omega] at h

def seed (W a : ℕ) := powerMod (2*inverse W) W (a.log2+1) a

theorem seed_spec (W a : ℕ) :
    seed W a ≡ (2*inverse W)^a [MOD W] := by
  apply powerMod_spec
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) a

def scan (W n g C : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, i, u =>
      (decide (317*i+200 ≤ 200*g) || clear (u >>> n) C g) &&
        scan W n g C len (i+1) ((u*(2*inverse W))%W)

theorem scan_spec (pass : scan W n g C len lo U=true)
    (start : U ≡ (2*inverse W)^lo [MOD W]) (left : lo ≤ a) (right : a < lo+len) :
    317*a+200 ≤ 200*g ∨
      ∃ u, u ≡ (2*inverse W)^a [MOD W] ∧ clear (u >>> n) C g=true := by
  induction len generalizing lo U with
  | zero => omega
  | succ len ih =>
    rw [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
    rcases left.eq_or_lt with rfl|lt
    · exact pass.1.imp_right (fun clear => ⟨U,start,clear⟩)
    have next := (Nat.mod_modEq _ _).trans (start.mul_right (2*inverse W))
    rw [← pow_succ] at next
    exact ih pass.2 next lt (by omega)

def part (n g C lo len : ℕ) :=
  let W := 2^(n+g+C)
  scan W n g C len lo (seed W lo)

def NoPattern (n g C lo len : ℕ) : Prop :=
  ∀ ⦃a : ℕ⦄, lo ≤ a → a < lo+len → 317*a+200 ≤ 200*g ∨
    ∃ u, u ≡ (2*inverse (2^(n+g+C)))^a [MOD 2^(n+g+C)] ∧ clear (u >>> n) C g=true

theorem NoPattern.of_part (p : part n g C lo len=true) : NoPattern n g C lo len := by
  intro a left right
  exact scan_spec p (seed_spec _ _) left right

theorem NoPattern.join (front : NoPattern n g C lo (len/2))
    (back : NoPattern n g C (lo+len/2) (len-len/2)) : NoPattern n g C lo len := by
  intro a left right
  rcases lt_or_ge a (lo+len/2) with lt|ge
  · exact front left lt
  exact back ge (by omega)

theorem NoPattern.bound (pass : NoPattern n g C 0 (n+1))
    (bits : B+1=n+g) (cap : 317*n < 200*m+198*(C+1))
    (w : Piece x a c) (zeros : 0 < c) (px : 0 < x)
    (large : 200 ≤ orbit shortcut (a+c) x) (floor : 2^m ≤ orbit shortcut (a+c) x)
    (size : x < 2^n) (d : 2^b ∣ orbit shortcut (a+c) x+1) : a+b ≤ B := by
  obtain ⟨an,len⟩ := w.first_zeros px zeros large size floor
  rcases pass (a:=a) (by omega) (by omega) with short|⟨u,rep,h⟩
  · exact short_first w zeros d size large (by omega)
  exact excluded w zeros d size (by omega : c ≤ C) bits rep h

end
end TwoRuns

section

variable {N t d x m n B g C : ℕ}

theorem Path.scanned (w : Path 2 d x t)
    (floor : ∀ s ≤ t, 2^m ≤ orbit shortcut s x)
    (big : 200 ≤ 2^m) (size : x < 2^n)
    (bits : B+1=n+g) (cap : 317*n < 200*m+198*(C+1))
    (pass : TwoRuns.NoPattern n g C 0 (n+1)) :
    oddSteps t x ≤ B := by
  have low : 2^m ≤ x := floor 0 (by omega)
  cases w with
  | @step _ c _ u b _ pre link last =>
    cases pre with
    | @step _ _ _ _ a _ front _ first =>
      cases front
      simp only [orbit,Nat.zero_add] at first last floor ⊢
      rw [oddSteps_add,first.odds,last.odds]
      have y := floor (a+c) (by omega)
      exact pass.bound bits cap first (link (by decide)) (by omega)
        (big.trans y) y size last.divides

theorem Window.scanned
    (guard : 200 ≤ 2^m ∧ n ≤ B ∧ 200*n+117*B ≤ 200*N+396 ∧
      317*n < 200*m+198*(C+1) ∧ B+1=n+g)
    (pass : TwoRuns.NoPattern n g C 0 (n+1)) : Window m n B N := by
  obtain ⟨big,nb,next,cap,bits⟩ := guard
  refine ⟨nb,?_⟩
  intro x t d w floor small
  have odds := w.scanned floor big small bits cap pass
  refine ⟨odds,fun last => of_height_le ?_⟩
  have h := w.two_height last (fun s le => big.trans (floor s le))
  have u : (oddSteps t x:ℝ) ≤ B := by exact_mod_cast odds
  have v : 200*(n:ℝ)+117*B ≤ 200*N+396 := by exact_mod_cast next
  linarith only [u,v,h,height_le small]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
