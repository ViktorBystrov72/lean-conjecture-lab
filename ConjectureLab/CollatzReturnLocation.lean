module

public import ConjectureLab.CollatzReturnCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The location of an integer visit

Divide by the power of three at the unique marked depth,
then use the same coordinate as for the rational exchange.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

open scoped Classical in
def depth (x : ℕ) := if h : Visit x then h.choose else 0

def location (x : ℕ) : ℚ := factor (symbol x)*(x/3^depth x : ℚ)

variable {x a b c : ℕ}

theorem depth_eq (m : c ∈ words) (e : x/3^a=c) : depth x=a := by
  have h : Visit x := ⟨a,e ▸ m⟩
  have q := symbol_eq m e
  rw [symbol,dite_eq_left h] at q
  rw [depth,dite_eq_left h]
  have u {i j : ℕ} (l : x/3^i=c) (r : x/3^j=c) : j ≤ i := by
    by_contra! lt
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [add_assoc,pow_add,← Nat.div_div_eq_div_mul,l] at r
    exact (Nat.div_lt_self (small_words c m).1
      (show 1 < 3^(d+1) by exact Nat.one_lt_pow (by omega) (by decide))).ne r
  exact le_antisymm (u e q) (u q e)

theorem at_head (m : c ∈ words) (e : x/3^a=c) :
    location x=factor c*((x:ℚ)/3^a) := by
  rw [location,symbol_eq m e,depth_eq m e]

theorem location_band (h : Visit x) : Band (location x) := by
  obtain ⟨a,m⟩ := h
  rw [at_head m rfl]
  apply inside m
  obtain ⟨l,r⟩ := head_bounds.mp (show x/3^a=x/3^a from rfl)
  unfold UnitAt
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),mul_comm,mul_comm _ ((3:ℚ)^a)]
  exact ⟨l,r⟩

def bitAt (x : ℕ) := carry (symbol x) (symbol (nextVisit x))

def position (x : ℕ) := place (symbol x)

theorem position_bounds (h : Visit x) : 4 ≤ position x ∧ position x ≤ 26 := by
  obtain ⟨a,m⟩ := h
  rw [position,symbol_eq m rfl]
  exact ⟨(tiles _ m).2.1,(tiles _ m).2.2.1⟩

structure Marked (x : ℕ) : Prop where
  pos : 0 < x
  miss : ¬ReachesOne step x
  hit : Visit x

theorem Marked.segment (m : Marked x) :
    ∃ i j a b, Hop 8192 (path x) (jumpTime x) i j a b := by
  obtain ⟨i,a,e⟩ := visit_mark.mp m.hit
  obtain ⟨j,b,h⟩ := miss_hop m.pos m.miss e
  exact ⟨_,_,_,_,h⟩

theorem Marked.next (m : Marked x) : Marked (nextVisit x) := by
  obtain ⟨i,j,a,b,h⟩ := m.segment
  exact ⟨shortcut_positive m.pos _,fun f => m.miss
    (reachesOne_of_shortcut_meeting (k := jumpTime x) (l := 0) rfl f),h.last.visit⟩

theorem Marked.time (m : Marked x) :
    position x+jumpTime x = 19+27*bitAt x+position (nextVisit x) := by
  obtain ⟨i,j,a,b,h⟩ := m.segment
  rw [position,position,bitAt,symbol_eq (List.get_mem words i) (show x/3^a=word i from h.first),
    symbol_eq (List.get_mem words j) (show nextVisit x/3^b=word j from h.last)]
  exact (rows _ h.true_graph).1


end
end ReturnRotation
end ConjectureLab.Collatz
