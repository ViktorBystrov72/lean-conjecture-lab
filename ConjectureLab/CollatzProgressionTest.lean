module

public import ConjectureLab.CollatzProgressionFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A descent test entirely inside one arithmetic progression

Fix any positive modulus and a residue. Both the input and
the witness may be restricted to that same residue. For each
start reaching one a large test supplies many witnesses in
each class at once, even for varying moduli within the budget.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M m d t k n s b y v : ℕ}

def ToClass (M b d k n : ℕ) :=
  ∃ y, y ≡ b [MOD M] ∧ orbit grow d n=2^k*orbit grow d y

def Test (M b s n : ℕ) := ToClass M b (420*s) s n

theorem Test.pass (h : Test M b s n) : Pass s n := by
  obtain ⟨y,_,g⟩ := h
  exact ⟨y,g⟩

theorem many_tests (pn : 0<n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ {s M k b : ℕ}, 0<M → depth M+b ≤ 420*s → allowance M+6*b ≤ k →
      A+210*k ≤ 210*s → ∃ X, ∀ c, ∃ S : Finset ℕ, S.card=2^b ∧ ∀ y ∈ S,
        y ≡ c [MOD M] ∧ y/2^k=X ∧ 2^k*X < y ∧
          orbit grow (420*s) n=2^s*orbit grow (420*s) y := by
  obtain ⟨A,_,h⟩ := after_one pn reach
  refine ⟨A,?_⟩
  intro s M k b pm dep room hi
  obtain ⟨z,w⟩ := h (420*s) (s+k) (by omega)
  rw [pow_add,mul_assoc] at w
  let v := 2^k*z
  have f : orbit grow (420*s) v=2^k*orbit grow (420*s) z := grow_scale _ _ _
  rw [← f] at w
  obtain ⟨X,_,g⟩ := box (source_pos pn w) pm f dep room
  refine ⟨X,fun c => ?_⟩
  obtain ⟨S,e,q⟩ := g c
  exact ⟨_,e,fun y r => by
    obtain ⟨l,h',u,a⟩ := q y r
    exact ⟨l,h',u,by rw [a,w]⟩⟩

theorem tests_after_one (pn : 0<n) (reach : ReachesOne step n) (pm : 0<M) :
    ∃ A : ℕ, ∀ s ≥ A, ∀ b, Test M b s n := by
  obtain ⟨A,h⟩ := many_tests pn reach
  refine ⟨A+allowance M+depth M,fun s hs b => ?_⟩
  obtain ⟨X,f⟩ := h (s := s) (k := allowance M) (b := 0) pm (by omega) le_rfl (by omega)
  obtain ⟨S,e,g⟩ := f b
  obtain ⟨y,p⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos 0)
  exact ⟨y,(g y p).1,(g y p).2.2.2⟩

theorem test_iff_late (pn : 0<n) (pm : 0<M) (b : ℕ) :
    ReachesOne step n ↔ ∃ s, n^5 ≤ 2^s ∧ 0<s ∧ Test M b s n := by
  constructor
  · intro reach
    obtain ⟨A,h⟩ := tests_after_one pn reach pm
    have p := Nat.pow_pos (n := 5) pn
    exact ⟨A+n^5,(Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le,by omega,h _ (by omega) b⟩
  rintro ⟨s,l,p,g⟩
  exact (reaches_iff_late pn).mpr ⟨s,l,p,g.pass⟩

theorem sufficient (pm : 0<M) (b : ℕ) :
    CollatzConjecture ↔ ∀ n, 0<n → n ≡ b [MOD M] → ReachesOne step n := by
  refine ⟨fun h n p _ => h n p,?_⟩
  intro h n pn
  obtain ⟨j,t,_,_,_,g⟩ := schedule pm
  have u : ¬3 ∣ orbit grow 1 n := unit_at pn (by decide)
  obtain ⟨y,w,e⟩ := g _ u b
  have py : 0<y := by
    by_contra! z
    have a := image_of_path w
    rw [show y=0 by omega,zero_image] at a
    exact (Nat.mul_pos (Nat.two_pow_pos _) (positive pn 1)).ne a
  obtain ⟨k,hk⟩ := odd_clock pn 1
  have r := restore k n
  rw [hk] at r
  have meet : orbit shortcut (t+k) y = orbit shortcut k n := by
    rw [shortcut_orbit_add,w.1,r,(halves _ _).1]
  exact reachesOne_of_shortcut_meeting meet.symm (h y py e)

theorem collatz_iff_test (pm : 0<M) (b : ℕ) :
    CollatzConjecture ↔ ∀ n, 0<n → n ≡ b [MOD M] → ∃ s, 0<s ∧ Test M b s n := by
  constructor
  · intro h n pn _
    obtain ⟨s,_,p,f⟩ := (test_iff_late pn pm b).mp (h n pn)
    exact ⟨s,p,f⟩
  intro h
  apply (sufficient pm b).mpr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pn e
    by_contra miss
    obtain ⟨s,p,y,ey,f⟩ := h n pn e
    have py := source_pos pn f
    have lt := contracts pn miss p f
    have l : y < n := by
      by_contra! bad
      exact lt.not_ge ((Nat.pow_le_pow_left bad 5).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)))
    exact witness_miss pn miss f (ih y l py ey)

end
end Progressions
end ConjectureLab.Collatz
