module

public import ConjectureLab.CollatzHeightRanks
public import ConjectureLab.CollatzHeightRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# How many different large odd values a given return would require

First sum a weighted count over all complete blocks in the segment.
At the particular length 355,504,839,929 a repeated value within one
lap would split it into two returns, both longer than half the lap.
Thus visits count distinct values in that case.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Real Periods

variable {x M k t d : ℕ} {A B : ℝ}

theorem High.weight_estimate (h : High (2^71) x k) (p : 0 < M)
    (c : counts k x = (t,d)) (w : Weight A B) :
    ((d:ℝ)-665)*A ≤ 3*M*(log (orbit step k x) - log x + gap t d) + B*visits M x k := by
  induction d using Nat.strong_induction_on generalizing x t k with
  | ind d ih =>
    by_cases l : d < 665
    · have a := (h.cost (by decide) c).1
      have u := nonneg_of_mul_nonneg_right a (by positivity : (0:ℝ) < ↑((2:ℕ)^71))
      have q : (d:ℝ) ≤ 665 := by exact_mod_cast l.le
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) w.1).trans
        (add_nonneg (mul_nonneg (by positivity) u)
          (mul_nonneg w.2.1 (Nat.cast_nonneg _)))
    have m : 665 ≤ d := by omega
    obtain ⟨j,b,s,u,rfl,a,z⟩ := cut c m
    have f : High (2^71) x j := fun i l => h i (by omega)
    have v := f.weight_block p a w
    have q := Nat.add_sub_of_le b
    have r := ih (d-665) (by omega) (h.part q.le) z
    have e : orbit step (k-j) (orbit step j x) = orbit step k x := by rw [← travel,q]
    have g : visits M x k = visits M x j + visits M (orbit step j x) (k-j) :=
      by simpa only [q] using visits_add M x j (k-j)
    rw [e] at r
    rw [g]
    unfold gap at *
    rw [Nat.cast_sub m] at r
    push_cast at v r ⊢
    linarith only [v,r]

theorem High.return_population (h : High (2^71) x k) (p : 0 < M)
    (c : counts k x = (t,d)) (e : orbit step k x = x) (w : Weight A B) :
    ((d:ℝ)-665)*A ≤ 3*M*gap t d + B*visits M x k := by
  simpa only [e,sub_self,zero_add] using h.weight_estimate p c w

theorem High.simple_lap (h : High (2^71) x 355504839929) (e : orbit step 355504839929 x = x) :
    Set.InjOn (fun i => orbit step i x) (range 355504839929) := by
  have high (s : ℕ) : 2^71 ≤ orbit step s x := by
    obtain ⟨i,l,b⟩ := lap_reduce (by decide) e s
    exact b ▸ h i l.le
  have f (i : ℕ) (j : ℕ) (l : i < j) (u : j < 355504839929)
      (q : orbit step i x = orbit step j x) : False := by
    have a : High (2^71) (orbit step i x) (j-i) := by
      intro t _
      rw [← travel]
      exact high _
    have b : High (2^71) (orbit step j x) (355504839929-(j-i)) := by
      intro t _
      rw [← travel]
      exact high _
    have a₁ : orbit step (j-i) (orbit step i x) = orbit step i x := by
      rw [← travel,Nat.add_sub_of_le l.le,q]
    have b₁ : orbit step (355504839929-(j-i)) (orbit step j x) = orbit step j x := by
      rw [← travel,show j+(355504839929-(j-i)) = 355504839929+i by omega,travel,e,q]
    have r := (a.only_time (by omega) (by omega) (by rw [a₁]; omega) (by rw [a₁]; omega)).1
    have s := (b.only_time (by omega) (by omega) (by rw [b₁]; omega) (by rw [b₁]; omega)).1
    omega
  intro i l j u q
  rcases lt_trichotomy i j with a|a|a
  · exact (f i j a (mem_range.mp u) q).elim
  · exact a
  exact (f j i a (mem_range.mp l) q.symm).elim

def largeOdds (M x k : ℕ) :=
  ((range k).filter fun j => orbit step j x % 2 = 1 ∧ M < orbit step j x).image
    (fun j => orbit step j x)

theorem High.large_card (h : High (2^71) x 355504839929) (e : orbit step 355504839929 x = x)
    (M : ℕ) : (largeOdds M x 355504839929).card = visits M x 355504839929 :=
  card_image_of_injOn ((h.simple_lap e).mono (filter_subset _ _))

theorem High.population (h : High (2^71) x 355504839929) (e : orbit step 355504839929 x = x) :
    71285118046 ≤ (largeOdds (12*2^71) x 355504839929).card ∧
    352361877 ≤ (largeOdds (31*2^71) x 355504839929).card := by
  obtain ⟨_,g⟩ := cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl
  have a := h.return_population (by decide : 0 < 12*2^71) (h.long_counts e) e capped_weight
  have b := h.return_population (by decide : 0 < 31*2^71) (h.long_counts e) e full_weight
  rw [h.large_card e,h.large_card e]
  push_cast at a b g
  norm_num at g
  constructor
  · by_contra! s
    have u : (visits (12*2^71) x 355504839929:ℝ) ≤ 71285118045 :=
      by exact_mod_cast Nat.le_of_lt_succ s
    change (visits 28334198897217871282176 x 355504839929:ℝ) ≤ 71285118045 at u
    linarith only [a,g,u]
  by_contra! s
  have u : (visits (31*2^71) x 355504839929:ℝ) ≤ 352361876 :=
    by exact_mod_cast Nat.le_of_lt_succ s
  change (visits 73196680484479500812288 x 355504839929:ℝ) ≤ 352361876 at u
  linarith only [b,g,u]

end ConjectureLab.Collatz.Returns
