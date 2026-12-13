module

public import ConjectureLab.CollatzMarkerSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Using the finite return search to test for escape

Any missed sufficiently close pair rules out escape from the given
start. A cofinal sequence of missed records would rule it out for
every positive start. This implication allows different orbits to
have the same finite candidate list.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {n p u x i B : ℕ}

theorem near_iff (lo : 3^u < 2^p) :
    Near n p u ↔ n ≤ 3^u/(3*gap p u) := by
  have pos : 0 < gap p u := Nat.sub_pos_of_lt lo
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have g : gap p u + 3^u = 2^p := Nat.sub_add_cancel lo.le
  constructor
  · intro h
    have e := h.2
    rw [← g] at e
    nlinarith only [e]
  · intro h
    exact ⟨lo,by rw [← g]; nlinarith only [h]⟩

theorem forces_search (pn : 0 < n) (inj : InjectiveOrbit n) (near : Near n p u) :
    search p u = true := by
  obtain ⟨i,k,l,y,_,a⟩ := forced inj pn near
  exact (search_iff near.1).mpr ⟨_,k,l,y,a⟩

theorem empty (lo : 3^u < 2^p) (none : search p u = false) (pn : 0 < n)
    (le : n ≤ 3^u/(3*gap p u)) : ¬InjectiveOrbit n := by
  intro inj
  have yes := forces_search pn inj ((near_iff lo).mpr le)
  rw [none] at yes
  contradiction

theorem no_escape_of_empty
    (miss : ∀ B, ∃ p u, B < p ∧ Record p u ∧ search p u = false) : NoEscape := by
  intro n pn
  obtain ⟨q,v,near⟩ := near_exists n
  obtain ⟨p,u,lt,r,fail⟩ := miss q
  exact empty r.gap fail pn ((near_iff r.gap).mp (r.later lt near))

theorem escape_iff_hit (pn : 0 < n) :
    InjectiveOrbit n ↔ ∀ B, ∃ p u i, B < p ∧ Record p u ∧ Found p u (orbit shortcut i n) := by
  rw [escape_iff pn]
  constructor
  · intro many B
    obtain ⟨p,u,i,k,l,y,lt,r,a⟩ := many B
    exact ⟨p,u,i,lt,r,(found_iff r.gap).mpr ⟨k,l,y,a⟩⟩
  · intro many B
    obtain ⟨p,u,i,lt,r,f⟩ := many B
    obtain ⟨k,l,y,a⟩ := (found_iff r.gap).mp f
    exact ⟨p,u,i,k,l,y,lt,r,a⟩

/-- On a hypothetical escaping orbit each finite search at a close
pair has a winner whose minimum is itself on the same escaping orbit. -/
theorem escaping_minimum (pn : 0 < n) (inj : InjectiveOrbit n) (near : Near n p u) :
    ∃ m ≤ cap p u, ∃ j ≤ p, ∃ l ≤ p, good p u m j l = true ∧ InjectiveOrbit m ∧
      ∃ s, orbit shortcut s n = m := by
  obtain ⟨t,k,l,y,_,r⟩ := forced inj pn near
  obtain ⟨m,i,h⟩ := r.bottom
  have len := r.length
  have hit : orbit shortcut (t+i) n = m := by rw [shortcut_orbit_add,h.value]
  exact ⟨m,(h.band r near.1).upper near.1,k-i,by omega,l,by omega,(h.code r near.1).1,
    hit ▸ inj.tail (t+i),t+i,hit⟩

/-- A finite common horizon for repetitions at the candidate minima. -/
def Settled (p u H : ℕ) : Prop :=
  ∀ m ≤ cap p u, ∀ j ≤ p, ∀ l ≤ p, good p u m j l = true →
    ∃ a ≤ H, ∃ b ≤ H, a < b ∧ orbit shortcut a m = orbit shortcut b m

theorem settled_of_no_escape (none : NoEscape) (p u : ℕ) : ∃ H, Settled p u H := by
  have each (m : ℕ) : ∃ a b, a < b ∧ orbit shortcut a m = orbit shortcut b m := by
    rcases Nat.eq_zero_or_pos m with rfl | pos
    · exact ⟨0,1,by decide,rfl⟩
    obtain ⟨i,k,lt,e⟩ := (repeated_iff_cycle m).mp (none m pos)
    exact ⟨i,i+k,by omega,by rw [shortcut_orbit_add,e]⟩
  choose a b goodPair using each
  refine ⟨(range (cap p u+1)).sup b,fun m hm _ _ _ _ _ => ?_⟩
  have bound := le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hm))
  exact ⟨a m,(goodPair m).1.le.trans bound,b m,bound,goodPair m⟩

theorem no_escape_iff :
    NoEscape ↔ ∀ B, ∃ p u H, B < p ∧ Record p u ∧ Settled p u H := by
  constructor
  · intro none B
    obtain ⟨p,u,lt,r⟩ := records_unbounded B
    obtain ⟨H,settled⟩ := settled_of_no_escape none p u
    exact ⟨p,u,H,lt,r,settled⟩
  · intro many n pn inj
    obtain ⟨q,v,near⟩ := near_exists n
    obtain ⟨p,u,H,lt,r,test⟩ := many q
    obtain ⟨m,hm,j,hj,l,hl,ok,esc,_⟩ := escaping_minimum pn inj (r.later lt near)
    obtain ⟨a,_,b,_,less,eq⟩ := test m hm j hj l hl ok
    exact less.ne (esc eq)


end
end Markers
end ConjectureLab.Collatz
