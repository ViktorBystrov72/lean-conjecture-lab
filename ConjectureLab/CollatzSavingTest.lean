module

public import ConjectureLab.CollatzSavingLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Testing for a visit to one by saving one step in 420

For an individual start a sufficiently late successful test decides
that the orbit reaches one. In the universal statement no delay is
needed, since every early success at a missed start gives descent.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m d s k : ℕ}

/-- A delayed test uses only the depth and the desired saving.
There is no prescribed lower bound on the size of the witness. -/
def Pass (s n : ℕ) : Prop := Can (420*s) s n

theorem coverage :
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, 210*worst d ≤ 419*d := by
  obtain ⟨D,hD,h⟩ := Routing.inverse_speed
  refine ⟨D,hD,fun d hd => ?_⟩
  have le : worst d ≤ 419*d/210 := by
    apply worst_le.mpr
    intro x u
    obtain ⟨e,y,b,_,_,a⟩ := h d hd x u
    have l : e ≤ 419*d/210 := by omega
    have p := a.pad (419*d/210-e)
    rw [Nat.sub_add_cancel l] at p
    exact ⟨_,p⟩
  omega

theorem after_one (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, 0 < A ∧ ∀ d k : ℕ, A + 210*k ≤ d → Can d k n := by
  obtain ⟨a,t,h⟩ := (reaches_iff_grow pn).mp reach
  obtain ⟨D,hD,c⟩ := coverage
  refine ⟨D+420*a,by omega,fun d k le => ?_⟩
  have l : a ≤ d := by omega
  have im : orbit grow d n = 2^(t+2*(d-a)) := by
    rw [← Nat.add_sub_of_le l,grow_add,h,grow_powers]
    congr 3
    omega
  apply enough pn (by omega)
  rw [im]
  exact Nat.pow_dvd_pow _ (by have := c d (by omega); omega)

theorem eventual (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S, Pass s n := by
  obtain ⟨A,p,h⟩ := after_one pn reach
  exact ⟨A,p,fun s l => h _ _ (by omega)⟩

theorem early (pn : 0 < n) (miss : ¬ReachesOne step n) (hs : 0 < s)
    (h : Pass s n) : 2^s < n^5 := by
  obtain ⟨y,e⟩ := h
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (source_pos pn e))).trans_lt
    (contracts pn miss hs e)

theorem reaches_iff_late (pn : 0 < n) :
    ReachesOne step n ↔ ∃ s : ℕ, n^5 ≤ 2^s ∧ 0 < s ∧ Pass s n := by
  constructor
  · intro r
    obtain ⟨S,p,h⟩ := eventual pn r
    refine ⟨S+n^5,?_,by omega,h _ (by omega)⟩
    exact (show n^5 ≤ S+n^5 by omega).trans Nat.lt_two_pow_self.le
  · rintro ⟨s,l,p,h⟩
    exact Classical.byContradiction fun miss => l.not_gt (early pn miss p h)

theorem witness_miss (pn : 0 < n) (miss : ¬ReachesOne step n)
    (e : orbit grow d n = 2^k * orbit grow d m) : ¬ReachesOne step m := by
  intro r
  obtain ⟨a,i,q⟩ := (reaches_iff_grow (source_pos pn e)).mp r
  apply miss
  apply (reaches_iff_grow pn).mpr
  refine ⟨d+a,k+(i+2*d),?_⟩
  rw [grow_add,e,grow_scale,← grow_add,add_comm d,grow_add,q,grow_powers]
  simp only [pow_add]

theorem smaller (pn : 0 < n) (miss : ¬ReachesOne step n) (hs : 0 < s)
    (h : Pass s n) : ∃ m, 0 < m ∧ m < n ∧ ¬ReachesOne step m := by
  obtain ⟨m,e⟩ := h
  have p := source_pos pn e
  have lt := contracts pn miss hs e
  have b : m < n := by
    by_contra! bad
    exact lt.not_ge ((Nat.pow_le_pow_left bad 5).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)))
  exact ⟨m,p,b,witness_miss pn miss e⟩

/-- For universal coverage it suffices to save the indicated number
once on each positive input. A hypothetical least exception cannot
pass even an early test. -/
theorem collatz_iff_pass :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ s : ℕ, 0 < s ∧ Pass s n := by
  constructor
  · intro c n pn
    obtain ⟨S,p,h⟩ := eventual pn (c n pn)
    exact ⟨S,p,h S le_rfl⟩
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pn
      by_contra miss
      obtain ⟨s,p,q⟩ := h n pn
      obtain ⟨m,pm,lt,b⟩ := smaller pn miss p q
      exact b (ih m lt pm)

/-- Above the initial transient, the test has the same threshold as
at one, shifted by a constant number of binary digits. -/
theorem phase (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ a i, ∀ d ≥ a, 0 < d → ∀ k,
      (Can d k n ↔ k + cost d 1 + 2*a ≤ i+2*d) := by
  obtain ⟨a,i,h⟩ := (reaches_iff_grow pn).mp reach
  refine ⟨a,i,fun d l hd k => ?_⟩
  have r : Read d n (i+2*(d-a)) 1 := by
    refine ⟨?_,by decide⟩
    rw [mul_one,← Nat.add_sub_of_le l,grow_add,h,grow_powers]
    congr 3
    omega
  rw [r.can_iff pn hd]
  omega

/-- The delayed test eventually has a fixed truth value at each
positive start, including the case of a hypothetical other cycle. -/
theorem stabilizes (pn : 0 < n) :
    ∃ S, ∀ s ≥ S, (Pass s n ↔ ReachesOne step n) := by
  by_cases r : ReachesOne step n
  · obtain ⟨S,_,h⟩ := eventual pn r
    exact ⟨S,fun s l => iff_of_true (h s l) r⟩
  · refine ⟨n^5,fun s l => iff_of_false (fun h => ?_) r⟩
    have hs := (Nat.pow_pos pn : 0 < n^5).trans_le l
    exact (early pn r hs h).not_ge (l.trans Nat.lt_two_pow_self.le)

end
end Savings
end ConjectureLab.Collatz
