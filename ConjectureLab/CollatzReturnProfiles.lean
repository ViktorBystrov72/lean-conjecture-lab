module

public import ConjectureLab.CollatzReturnBinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Realizing the binary schedules on shortcut orbits

A sufficiently deep integer list gives one of the binary profiles.
All profiles can be realized above any floor before a fixed target,
and any escaping orbit eventually uses them exclusively at each
fixed length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {x a n M y : ℕ} {b : Profile n}

theorem actual_mem {v : List ℕ} (h : Reads x a v) (len : v.length = n+1) (l : 48*n ≤ a) :
    actual n x ∈ binary n :=
  mem_image.mpr ⟨_,h.listed len l,actual_profile ⟨_,h⟩ len⟩

theorem realize_profile (p : b ∈ binary n) (pm : 0 < M) (u : ¬3 ∣ y) (B : ℕ) :
    ∃ t d, 38*n < t ∧ ∀ c, ∃ x, x ≡ c [MOD M] ∧ Visit x ∧ b=actual n x ∧
      (∀ k ≤ 38*n, B < path x k) ∧ Path t d x y := by
  obtain ⟨v,m,rfl⟩ := mem_image.mp p
  obtain ⟨a,t,d,_,l,f⟩ := realize_list m pm u B
  refine ⟨t,d,l,fun c => ?_⟩
  obtain ⟨x,r,h,k,g⟩ := f c
  refine ⟨x,r,?_,actual_profile ⟨a,h⟩ (mem_catalogue m).1,k,g⟩
  obtain ⟨i,w,_,q⟩ := h
  exact ⟨a,q.first.2.2 ▸ q.first.2.1⟩

theorem Marked.chain (m : Marked x) (n : ℕ) :
    ∃ a c w, Chain x a c w ∧ w.length=n := by
  have aux (j : Slot) (a : ℕ) (q : Mark x j a) :
      ∃ w, Chain x a (word j) w ∧ w.length=n := by
    induction n generalizing x j a with
    | zero => exact ⟨[],.single (high_miss m.pos m.miss 0) (List.get_mem words _) q,rfl⟩
    | succ n ih =>
      obtain ⟨k,b,h⟩ := miss_hop m.pos m.miss q
      obtain ⟨w,g,l⟩ := ih m.next k b h.last
      exact ⟨_,.extend h g,by rw [List.length_cons,l]⟩
  obtain ⟨i,a,e⟩ := visit_mark.mp m.hit
  exact ⟨_,_,aux i a e⟩

theorem Marked.listed (m : Marked x) (high : 2^20*3^(48*n) ≤ x) :
    actual n x ∈ binary n := by
  obtain ⟨a,c,w,h,l⟩ := m.chain n
  have p : Reads x a (c::w) := ⟨_,_,rfl,h⟩
  exact actual_mem p (by rw [List.length_cons,l]) (large_depth p high)

theorem Marked.late (m : Marked x) (inj : InjectiveOrbit x) (n : ℕ) :
    ∃ J, ∀ j ≥ J, actual n (state j x) ∈ binary n := by
  obtain ⟨J,hi⟩ := (injectiveOrbit_iff_escape _).mp inj (2^20*3^(48*n))
  refine ⟨J,fun j l => (m.iterate j).listed ?_⟩
  rw [(ticks_spec j x).2.2]
  exact hi _ (l.trans (ticks_spec j x).1)


end
end ReturnRotation
end ConjectureLab.Collatz
