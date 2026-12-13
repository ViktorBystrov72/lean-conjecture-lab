module

public import ConjectureLab.CollatzProgressionObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One residue test for a fixed integer and arbitrarily long failures

For a single start n, taking the witness in the zero class
modulo n removes the lower threshold on the test index. On
any fixed progression, no finite range of depths suffices,
even if one only tries to cover starts that actually reach one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M n s a b B : ℕ}

theorem diagonal (pn : 0<n) :
    ReachesOne step n ↔ ∃ s, 0<s ∧ ∃ q, 0<q ∧
      orbit grow (420*s) n=2^s*orbit grow (420*s) (n*q) := by
  constructor
  · intro g
    obtain ⟨s,_,p,y,e,w⟩ := (test_iff_late pn pn 0).mp g
    obtain ⟨q,rfl⟩ := Nat.modEq_zero_iff_dvd.mp e
    have pos := source_pos pn w
    have pq : 0 < q := by by_contra! h; rw [show q=0 by omega,mul_zero] at pos; omega
    exact ⟨s,p,q,pq,w⟩
  rintro ⟨s,p,q,pq,f⟩
  by_contra miss
  have g := contracts pn miss p f
  exact g.not_ge ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right n pq) 5).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)))

theorem reaches_in_class (pm : 0<M) (a B : ℕ) :
    ∃ n, B<n ∧ n ≡ a [MOD M] ∧ ReachesOne step n := by
  let m := M*(B+2)
  let c := M*(B+1)+a%M
  have p : 0 < m := by unfold m; positivity
  obtain ⟨d,t,_,_,_,h⟩ := schedule p
  obtain ⟨n,q,e⟩ := h 1 (by decide) c
  have hi : c < m := by
    unfold c m
    rw [show B+2=B+1+1 by omega,mul_add M (B+1),mul_one]
    exact Nat.add_lt_add_left (Nat.mod_lt _ pm) _
  have lo : B<c := by
    have h := Nat.le_mul_of_pos_left (B+1) pm
    unfold c
    omega
  have u : n%m=c := Eq.trans e (Nat.mod_eq_of_lt hi)
  have w := Nat.mod_le n m
  rw [u] at w
  have f : c ≡ a [MOD M] := (Nat.mul_add_mod _ _ _).trans (Nat.mod_mod _ _)
  exact ⟨_,lo.trans_le w,(e.of_dvd (dvd_mul_right M (B+2))).trans f,
    (reachesOne_iff_shortcut _).mpr ⟨_,q.1⟩⟩

theorem no_cutoff (pm : 0<M) (a N B : ℕ) :
    ∃ n, B<n ∧ n ≡ a [MOD M] ∧ ReachesOne step n ∧
      ∀ d ≤ N, ∀ k, 0<k → ¬ToClass M a d k n := by
  obtain ⟨c,f⟩ := fails_block pm a N
  obtain ⟨n,l,e,r⟩ := reaches_in_class (Nat.mul_pos pm (Nat.two_pow_pos (N+1))) c B
  exact ⟨n,l,(f n e).1,r,(f n e).2⟩

theorem long_delay (pm : 0<M) (a N B : ℕ) :
    ∃ n, B<n ∧ n ≡ a [MOD M] ∧ ReachesOne step n ∧
      (∀ s ≤ N, 0<s → ¬Test M a s n) ∧ ∃ A, ∀ s ≥ A, Test M a s n := by
  obtain ⟨n,l,e,r,g⟩ := no_cutoff pm a (420*N) B
  obtain ⟨A,h⟩ := tests_after_one (by omega) r pm
  exact ⟨n,l,e,r,fun s q hs => g (420*s) (by omega) s hs,A,fun s hs => h s hs a⟩

end
end Progressions
end ConjectureLab.Collatz
