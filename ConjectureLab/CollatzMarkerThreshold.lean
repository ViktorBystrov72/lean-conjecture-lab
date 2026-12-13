module

public import ConjectureLab.CollatzCutOrbits
public import ConjectureLab.CollatzPartnerRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Crossing a fixed ratio along one orbit

Every fixed threshold strictly above three to the u-th power
eventually dominates the u-step image along any escaping shortcut
orbit. A close threshold starts on the other side. We keep the last
crossing so that every subsequent shortcut state is controlled.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {n m x p u : ℕ}

def Near (x p u : ℕ) : Prop := 3^u < 2^p ∧ 3*x*2^p ≤ (3*x+1)*3^u

def Over (p u x : ℕ) : Prop := 2^p*x ≤ orbit grow u x

/-- A local threshold crossing, with no restriction beyond the next step. -/
structure Down (p u x : ℕ) : Prop where
  over : Over p u x
  next : orbit grow u (shortcut x) < 2^p*shortcut x

structure Last (p u x : ℕ) : Prop where
  over : Over p u x
  after : ∀ i > 0, ¬Over p u (orbit shortcut i x)

theorem Near.long (h : Near x p u) : 0 < p := by
  by_contra! le
  have := h.1
  rw [Nat.eq_zero_of_le_zero le,pow_zero] at this
  exact not_lt_of_ge (Nat.pow_pos (by decide : 0 < 3)) this

theorem Near.rises (h : Near x p u) (px : 0 < x) : 0 < u := by
  by_contra! le
  obtain ⟨a,b⟩ := h
  rw [Nat.eq_zero_of_le_zero le,pow_zero] at a b
  have l : 2 ≤ 2^p := a
  nlinarith

theorem Near.smaller (h : Near x p u) (le : m ≤ x) : Near m p u := by
  obtain ⟨lt,hi⟩ := h
  exact ⟨lt,by nlinarith⟩

theorem first_increment (px : 0 < x) (hu : 0 < u) :
    (3*x+1)*3^u ≤ 3 * orbit grow u x := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have a : 3*x+1 ≤ grow x := by
    rw [grow,ite_eq_right px.ne']
    exact Nat.add_le_add_left (Nat.two_pow_pos _) _
  rw [orbit,pow_succ]
  have b := (Nat.mul_le_mul_left (3^v) a).trans (grow_lower (grow x) v)
  nlinarith only [b]

theorem Near.initial (h : Near x p u) (px : 0 < x) : Over p u x := by
  have a := h.2.trans (first_increment px (h.rises px))
  unfold Over
  nlinarith only [a]

theorem eventually_under (inj : InjectiveOrbit n) (pn : 0 < n) (lo : 3^u < 2^p) :
    ∃ T : ℕ, ∀ t ≥ T, ¬Over p u (orbit shortcut t n) := by
  obtain ⟨B,good⟩ := uniform_growth (2^p)
  obtain ⟨T,floor⟩ := (injectiveOrbit_iff_escape n).mp inj B
  refine ⟨T,fun t lt over => ?_⟩
  have high (j : ℕ) : B ≤ orbit shortcut j (orbit shortcut t n) := by
    rw [← shortcut_orbit_add]
    exact floor _ (by omega)
  have h := (Nat.mul_le_mul_left (2^p) over).trans (good _ (inj.tail t) high u)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
  have e := Nat.le_of_mul_le_mul_right h (shortcut_positive pn t)
  have a := Nat.mul_le_mul_left (2^p) (show 3^u+1 ≤ 2^p from lo)
  nlinarith only [lo,a,e]

theorem last_index (P : ℕ → Prop) (start : P 0) (bounded : ∃ T, ∀ t ≥ T, ¬P t) :
    ∃ t, P t ∧ ∀ i > 0, ¬P (t+i) := by
  classical
  let T := Nat.find bounded
  have tail : ∀ t ≥ T, ¬P t := Nat.find_spec bounded
  have pos : 0 < T := lt_of_not_ge (fun h => tail 0 h start)
  refine ⟨T-1,?_,fun i hi => tail _ (by omega)⟩
  by_contra fail
  apply Nat.find_min bounded (show T-1 < T by omega)
  intro j hj
  by_cases e : j = T-1
  · rwa [e]
  · exact tail j (by omega)

theorem crossing (inj : InjectiveOrbit n) (pn : 0 < n) (near : Near n p u) :
    ∃ t, Last p u (orbit shortcut t n) := by
  obtain ⟨t,now,later⟩ := last_index (fun j => Over p u (orbit shortcut j n))
    (near.initial pn) (eventually_under inj pn near.1)
  exact ⟨t,now,fun i hi => by rw [← shortcut_orbit_add]; exact later i hi⟩

theorem Last.next (h : Last p u x) : orbit grow u (shortcut x) < 2^p*shortcut x :=
  lt_of_not_ge (h.after 1 (by decide))

theorem Last.down (h : Last p u x) : Down p u x := ⟨h.over,h.next⟩

theorem Down.odd (h : Down p u x) : x%2 = 1 := by
  by_contra bad
  have e : x = 2^1*shortcut x := by unfold shortcut; rw [pow_one]; split <;> omega
  have o := h.over
  unfold Over at o
  rw [e,grow_scale,Nat.mul_left_comm] at o
  exact not_lt_of_ge (Nat.le_of_mul_le_mul_left o (Nat.two_pow_pos 1)) h.next

theorem Last.odd (h : Last p u x) : x%2 = 1 := h.down.odd

theorem Last.high (h : Last p u x) (hu : 0 < u) (i : ℕ) (hi : 0 < i) :
    (3*orbit shortcut i x+1)*3^u < 3*orbit shortcut i x*2^p := by
  have a := first_increment (shortcut_positive (show 0 < x by have := h.odd; omega) i) hu
  have e : orbit grow u (orbit shortcut i x) < 2^p*orbit shortcut i x :=
    lt_of_not_ge (h.after i hi)
  nlinarith only [a,e]


end
end Markers
end ConjectureLab.Collatz
