module

public import ConjectureLab.CollatzShortLast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the twenty-gap scan for arbitrary competing paths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Partners Frontier Savings DyadicMin

variable {p q D M E d t s x y z u v : ℕ}

private theorem clock (p t g : ℕ) : p*2^(t+g) = (2^g*p)*2^t := by
  rw [pow_add]
  ring

/-- Carry the strict comparison backwards. The two products of the scale
and the remaining clock do not change when a gap is removed. -/
theorem scan_sound (a : Short d t x y) (b : Path s d u v) (o : ¬2 ∣ v)
    (r : p*v = q*y+D) (pos : 0 < p) (aff : p*z = M*y+E)
    (count : M*3^d = 3^20) (size : d ≤ 20) (c : scan d p q D M E = true)
    (win : (p*2^t)*u < (q*2^s)*x) :
    Blocked x ∧ (p*2^t)*u + q*2^s = (q*2^s)*x := by
  induction a generalizing s u v p q D M E with
  | start => simp [scan] at c
  | @last d t x y g a h short f _ ih =>
    obtain ⟨i,w,e,b',ow,l,j,rfl⟩ := split_rival b o
    rw [clock p t g,clock q i e] at win ⊢
    cases d with
    | zero =>
      cases h
      have uw : u = 2^i*w := image_of_path b'
      rw [show M = 3^19 by norm_num at count ⊢; omega] at c aff
      rw [pow_zero,mul_one,uw] at win ⊢
      have strict : (2^g*p)*w < (2^e*q)*x := by
        apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
        linarith only [win]
      obtain ⟨blocked,loss⟩ := last_forces c r pos aff short f l j strict
      exact ⟨blocked,by linarith only [congrArg (fun n => 2^i*n) loss]⟩
    | succ k =>
      obtain ⟨m,mul,step⟩ := split_difference r f j
      rcases scan_step c short l mul with cut|⟨le,eq|next⟩
      · have safe := discard h.spec.2.2 b' le_rfl step cut
        exfalso
        linarith only [safe,win]
      · have same : w = y := Nat.eq_of_mul_eq_mul_left (show 0 < 2^g*p by positivity)
          (by rw [← eq.1,eq.2] at step; omega)
        subst w
        rw [eq.1] at win
        have safe := (h.optimal (by omega)).least b'
        exfalso
        linarith only [Nat.mul_le_mul_left (2^e*q) safe,win]
      apply ih b' ow (by omega) (by positivity) _ _ (by omega) next win
      · linarith only [congrArg (fun i => 2^g*i) aff,congrArg (fun i => M*i) f]
      rw [pow_succ 3] at count
      linarith only [count]

theorem Short.better (a : Short 20 t x z) (b : Path s 20 u z)
    (win : 2^t*u < 2^s*x) : Blocked x ∧ 2^t*u + 2^s = 2^s*x := by
  simpa only [one_mul] using scan_sound a b a.spec.2.1
    (show 1*z = 1*z+0 by omega) (by decide) (z:=z) (M:=1) (E:=0)
    (by omega) (by decide) le_rfl scan_twenty (by simpa only [one_mul] using win)

private theorem partner_path (a : Short d t x z) {k : ℕ}
    (eq : orbit grow d u = 2^k*orbit grow d x) : Path (k+t) d u z := by
  have px : 0 < x := by have := a.spec.1; omega
  have pu : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega,zero_image] at eq
    exact (Nat.mul_pos (Nat.two_pow_pos k) (Savings.positive px d)).ne eq
  apply path_to_odd pu _ a.spec.2.1
  rw [eq,image_of_path a.spec.2.2,pow_add,mul_assoc]

/-- At every dyadic scale, a strictly smaller partner is forced to be
the immediate predecessor of the start, scaled by the same power of two. -/
theorem Short.smaller_partner (a : Short 20 t x z) {k : ℕ}
    (lt : u < 2^k*x) (eq : orbit grow 20 u = 2^k*orbit grow 20 x) :
    Blocked x ∧ u+2^k = 2^k*x := by
  obtain ⟨blocked,h⟩ := a.better (partner_path a eq) (by
    rw [add_comm k,pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lt (by positivity))
  rw [add_comm k,pow_add] at h
  exact ⟨blocked,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
    (by linarith only [h])⟩

end ConjectureLab.Collatz.Histories
