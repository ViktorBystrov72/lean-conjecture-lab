module

public import ConjectureLab.CollatzWheelGrid
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cutting at the least marked right endpoint

Rotate the circuit so that the least of the marked phases
comes first. Enumerate all visits from that point up to and
including the repeated initial visit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i j t : ℕ}

theorem visits_succ (X : ℕ → ℕ) (i : ℕ) :
    visits X (i+1) = visits X i + hits ref 27 (X i) := by
  simp only [← visit_count,total,sum_range_succ]

theorem visits_zero (X : ℕ → ℕ) : visits X 0 = 0 := by simp [visits]

theorem enumerate (lt : i < visits X p) :
    ∃ t < p, Visit (X t) ∧ visits X t=i := by
  induction p with
  | zero => rw [visits_zero] at lt; omega
  | succ p ih =>
    by_cases before : i < visits X p
    · obtain ⟨t,l,v,e⟩ := ih before
      exact ⟨t,by omega,v,e⟩
    rw [visits_succ] at lt
    by_cases v : Visit (X p)
    · rw [one reference (visit_iff.mp v)] at lt
      exact ⟨p,by omega,v,by omega⟩
    · rw [zero (fun h => v (visit_iff.mpr h))] at lt
      omega

theorem order_times (a : Visit (X i)) (_b : Visit (X j)) :
    visits X i < visits X j ↔ i < j :=
  ⟨fun lt => lt_of_not_ge fun le => lt.not_ge (visits_mono X le),
    fun lt => visits_strict lt a⟩

theorem same_time (a : Visit (X i)) (b : Visit (X j)) (eq : visits X i=visits X j) : i=j := by
  rcases lt_trichotomy i j with lt|e|lt
  · exact ((visits_strict lt a).ne eq).elim
  · exact e
  · exact ((visits_strict lt b).ne eq.symm).elim

structure Listing (X : ℕ → ℕ) (p u n w : ℕ) (T : ℕ → ℕ) : Prop extends Grid X p u n w where
  start : Visit (X 0)
  least : ∀ j < p, Visit (X j) → theta (X 0) ≤ theta (X j)
  spec : ∀ i ≤ n, T i ≤ p ∧ Visit (X (T i)) ∧ visits X (T i)=i

theorem Grid.listing (g : Grid X p u n w) : ∃ i < p, ∃ T, Listing (fromTime X i) p u n w T := by
  classical
  let s := (range p).filter (fun j => Visit (X j))
  have ne : s.Nonempty := card_pos.mp (g.size.symm ▸ g.rules.pos : 0 < visits X p)
  obtain ⟨i,m,minimal⟩ := exists_min_image s (fun j => theta (X j)) ne
  obtain ⟨a,b⟩ := mem_filter.mp m
  have ip := mem_range.mp a
  let Y := fromTime X i
  have f := g.turn i
  have v : Visit (Y 0) := b
  have least (j : ℕ) (l : j < p) (hit : Visit (Y j)) : theta (Y 0) ≤ theta (Y j) := by
    have hj : Y j = X ((i+j)%p) := by
      unfold Y fromTime
      rcases lt_or_ge (i+j) p with lt|le
      · rw [Nat.mod_eq_of_lt lt]
      · rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (show i+j-p<p by omega)]
        simpa only [Nat.sub_add_cancel le] using g.period (i+j-p)
    rw [hj] at hit ⊢
    exact minimal _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ g.long),hit⟩)
  have ex (j : ℕ) : ∃ t, j ≤ n → t ≤ p ∧ Visit (Y t) ∧ visits Y t=j := by
    rcases lt_trichotomy j n with lt|e|gt
    · obtain ⟨t,l,h,k⟩ := enumerate (lt.trans_eq f.size.symm)
      exact ⟨t,fun _ => ⟨l.le,h,k⟩⟩
    · exact ⟨p,fun _ => ⟨le_rfl,by change Visit (fromTime X i p); rw [f.loop]; exact v,f.size.trans e.symm⟩⟩
    · exact ⟨0,fun le => (gt.not_ge le).elim⟩
  choose T h using ex
  exact ⟨i,ip,T,f,v,least,h⟩

theorem Listing.first (l : Listing X p u n w T) : T 0=0 := by
  obtain ⟨_,a,b⟩ := l.spec 0 (Nat.zero_le _)
  exact same_time a l.start (b.trans (visits_zero X).symm)

theorem Listing.last (l : Listing X p u n w T) : T n=p := by
  obtain ⟨_,a,b⟩ := l.spec n le_rfl
  exact same_time a (show Visit (X p) by rw [l.loop]; exact l.start) (b.trans l.size.symm)

theorem Listing.strict (l : Listing X p u n w T) (lt : i < j) (le : j ≤ n) : T i < T j := by
  obtain ⟨_,a,b⟩ := l.spec i (lt.le.trans le)
  obtain ⟨_,c,d⟩ := l.spec j le
  exact (order_times a c).mp (by omega)

theorem Listing.complete (l : Listing X p u n w T) (lt : t < p) (h : Visit (X t)) :
    ∃ i < n, T i = t := by
  have a := (visits_strict lt h).trans_eq l.size
  obtain ⟨_,b,e⟩ := l.spec _ a.le
  exact ⟨_,a,same_time b h e⟩

end
end RecordWheel
end ConjectureLab.Collatz
