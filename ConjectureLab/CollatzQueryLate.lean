module

public import ConjectureLab.CollatzQueryCrowding

/-!
# Replacing infinite misses by finite deadlines

The predicates below are decidable without any convergence hypothesis.
In particular, a member of the finite set may still reach one later.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners Delays

variable {X x B : ℕ}

def late (B x : ℕ) : Bool :=
  let L := Blocks.allowance x B
  decide (¬(x ≤ 2^B ∧ Blocks.sample x (Blocks.checks L) = 1 ∧
    Blocks.odds x (Blocks.checks L) ≤ L))

def pending (X B : ℕ) := (Icc 1 X).filter fun x => late B x

def adjacent (X B : ℕ) := (pending X B).filter fun x =>
  x%8=4 ∧ x+1 ≤ X ∧ late B (x+1) ∧ 2^11 ∣ orbit grow 3 x

theorem late_iff (p : 0 < x) : late B x ↔ ¬∃ D ≤ B, Arrival x D := by
  rw [Blocks.by_time p B]
  simp only [late,decide_eq_true_eq]

theorem mem_pending : x ∈ pending X B ↔ 0 < x ∧ x ≤ X ∧ late B x := by
  rw [pending,mem_filter,mem_Icc]
  exact and_assoc

theorem pending_le (X B : ℕ) : (pending X B).card ≤ X := by
  have e : (Icc 1 X).card = X := by simp
  exact (card_le_card (filter_subset _ _)).trans_eq e

theorem late_lower (X B : ℕ) : (pending X B).card ≤ (adjacent (304*X) (B+13)).card := by
  obtain ⟨f,c,h⟩ := thirteen
  apply card_le_card_of_injOn f
  · intro x a
    obtain ⟨p,v,w⟩ := mem_pending.mp a
    have r := p.trans_le (c.lower p)
    have t (i) (l : i ≤ 1) : late (B+13) (f x+i) := by
      rw [late_iff (by omega)]
      rintro ⟨D,b,g⟩
      obtain ⟨N,n,u⟩ := (c.arrivals p l D).mp g
      exact (late_iff p).mp w ⟨N,by omega,n⟩
    obtain ⟨e,_,b,g⟩ := h _ p
    exact mem_filter.mpr ⟨mem_pending.mpr ⟨r,by omega,t 0 (by decide)⟩,e,by omega,t 1 le_rfl,
      ⟨_,g 0 (by decide)⟩⟩
  intro x a y b
  exact c.inj (mem_pending.mp a).1 (mem_pending.mp b).1

theorem pending_empty :
    (pending X B).card = 0 ↔ ∀ x : ℕ, 0 < x → x ≤ X → ∃ D ≤ B, Arrival x D := by
  rw [card_eq_zero]
  constructor
  · intro e x p l
    by_contra v
    have h := (mem_pending (X := X)).mpr ⟨p,l,(late_iff p).mpr v⟩
    rw [e] at h
    exact notMem_empty _ h
  intro h
  apply eq_empty_of_forall_notMem
  intro x a
  obtain ⟨p,l,v⟩ := mem_pending.mp a
  exact (late_iff p).mp v (h x p l)

theorem common_deadline (h : CollatzConjecture) (X : ℕ) :
    ∃ B, ∀ x : ℕ, 0 < x → x ≤ X → ∃ D ≤ B, Arrival x D := by
  induction X with
  | zero => exact ⟨0,by intros; omega⟩
  | succ X ih =>
    obtain ⟨B,b⟩ := ih
    obtain ⟨t,d,c⟩ := exists_clock (Nat.succ_pos X) (h _ (Nat.succ_pos X))
    refine ⟨B+(t+d),fun x p l => ?_⟩
    rcases l.eq_or_lt with rfl|e
    · exact ⟨t+d,by omega,c.first.2⟩
    obtain ⟨D,u,w⟩ := b x p (by omega)
    exact ⟨D,by omega,w⟩

end ConjectureLab.Collatz.Census
