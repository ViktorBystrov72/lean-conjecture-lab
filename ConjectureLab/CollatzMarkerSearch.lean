module

public import ConjectureLab.CollatzMarkerSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite return search using one minimum and two lengths

For each pair (p,u), the minimum, the number of true steps from
the minimum to the high endpoint and the length of the closing
suffix determine every other datum. The resulting list also bounds
the possible base vertices, which need not lie in the minimum band.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {p u x k l y m i j : ℕ}

/-- Reconstruct the base from a minimum, an exit time and a suffix length. -/
def base (m j l : ℕ) := orbit shortcut j m / 2^l

def good (p u m j l : ℕ) : Bool :=
  let x := base m j l
  let y := orbit shortcut j m
  decide (m%2 = 1 ∧ 2^p ≤ 2*gap p u*(m+1) ∧ (3*m+1)*gap p u < u*2^p ∧
    0 < j ∧ 3 ≤ l ∧ j+l ≤ p ∧ u+l ≤ p ∧ x%2 = 1 ∧ y%2 = 1 ∧
    2^l*x < y ∧ 3*y+1 < 2^l*(3*x+1) ∧ orbit shortcut (p-l-j) x = m ∧
    oddSteps (p-l) x = u ∧ ∀ a < p-l, m ≤ orbit shortcut a x)

theorem good_iff :
    good p u m j l = true ↔ Band p u m ∧ 0 < j ∧ j+l ≤ p ∧
      Bottom (base m j l) (p-l) m (p-l-j) ∧
      Return p u (base m j l) (p-l) l (orbit shortcut j m) := by
  simp only [good,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,pos,tl,len,_,ox,oy,lo,hi,eq,count,low⟩
    have endpt : orbit shortcut (p-l) (base m j l) = orbit shortcut j m := by
      have t := shortcut_orbit_add (p-l-j) j (base m j l)
      rwa [eq,Nat.sub_add_cancel (show j ≤ p-l by omega)] at t
    refine ⟨⟨a,b,c⟩,pos,len,⟨by omega,eq,?_⟩,by omega,⟨endpt,count⟩,ox,oy,lo,hi⟩
    intro t ht
    rcases lt_or_eq_of_le ht with lt | rfl
    · exact low t lt
    · rw [endpt]
      have mx : m ≤ base m j l := low 0 (by omega)
      exact mx.trans (Nat.div_le_self _ _)
  · rintro ⟨⟨a,b,c⟩,pos,len,h,r⟩
    exact ⟨a,b,c,pos,r.tail,len,by have := r.count; omega,r.odd,r.end_odd,
      r.low,r.high,h.value,r.segment.2,fun t ht => h.least t ht.le⟩

theorem Bottom.code (h : Bottom x k m i) (r : Return p u x k l y) (lo : 3^u < 2^p) :
    good p u m (k-i) l = true ∧ x = base m (k-i) l := by
  have hit := h.top r
  have first : base m (k-i) l = x := by rw [base,hit,r.head]
  have len := r.length
  have idx := h.index
  refine ⟨good_iff.mpr ?_,first.symm⟩
  rw [first,hit,show p-l = k by omega,show k-(k-i) = i by omega]
  exact ⟨h.band r lo,by omega,by omega,h,r⟩

def Found (p u x : ℕ) :=
  ∃ m ≤ cap p u, ∃ j ≤ p, ∃ l ≤ p, good p u m j l = true ∧ x = base m j l

def search (p u : ℕ) : Bool :=
  (List.range (cap p u+1)).any fun m =>
    (List.range (p+1)).any fun j => (List.range (p+1)).any fun l => good p u m j l

theorem found_iff (lo : 3^u < 2^p) :
    Found p u x ↔ ∃ k l y, Return p u x k l y := by
  constructor
  · rintro ⟨m,_,j,_,l,_,ok,rfl⟩
    exact ⟨_,_,_,(good_iff.mp ok).2.2.2.2⟩
  · rintro ⟨k,l,y,r⟩
    obtain ⟨m,i,h⟩ := r.bottom
    have len := r.length
    exact ⟨m,(h.band r lo).upper lo,k-i,by omega,l,by omega,h.code r lo⟩

theorem search_iff (lo : 3^u < 2^p) :
    search p u = true ↔ ∃ x k l y, Return p u x k l y := by
  simp only [search,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨m,hm,j,hj,l,hl,ok⟩
    exact ⟨_,(found_iff lo).mp ⟨m,hm,j,hj,l,hl,ok,rfl⟩⟩
  · rintro ⟨x,a⟩
    obtain ⟨m,hm,j,hj,l,hl,ok,_⟩ := (found_iff lo).mpr a
    exact ⟨m,hm,j,hj,l,hl,ok⟩

theorem search_size (lo : 3^u < 2^p) :
    (cap p u+1)*(p+1)^2 ≤ (6*p^16+1)*(p+1)^2 :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (cap_bound lo) 1)


end
end Markers
end ConjectureLab.Collatz
