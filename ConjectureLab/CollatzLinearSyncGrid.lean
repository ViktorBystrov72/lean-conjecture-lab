module

public import ConjectureLab.CollatzTiltMinimum
public import ConjectureLab.CollatzRoutePolylog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting distinct labels using the failed comparisons in each row
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

def point (t s x k i : ℕ) := label (t-s) k (cell s k x+i)

def strip (t s x k : ℕ) : Finset Row :=
  ((range k) ×ˢ (range 129)).image (fun a => point t s x a.1 a.2) ∪
    {point t s x k 0}

theorem strip_mem (t s x : ℕ) (l : k < m) (g : i < 129) :
    point t s x k i ∈ strip t s x m :=
  mem_union_left _ (mem_image.mpr ⟨(k,i),mem_product.mpr
    ⟨mem_range.mpr l,mem_range.mpr g⟩,rfl⟩)

theorem strip_end (t s x k : ℕ) : point t s x k 0 ∈ strip t s x k :=
  mem_union_right _ (mem_singleton_self _)

theorem strip_step (t s x k : ℕ) :
    strip t s x (k+1) ⊆ strip t s x k ∪
      (insert (point t s x (k+1) 0) ((range 129).image (point t s x k))) := by
  intro P h
  rcases mem_union.mp h with g|g
  · obtain ⟨⟨a,i⟩,g₁,rfl⟩ := mem_image.mp g
    obtain ⟨u,v⟩ := mem_product.mp g₁
    have l : a < k+1 := mem_range.mp u
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|e
    · exact mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ v))
    exact mem_union_left _ (strip_mem _ _ _ e (mem_range.mp v))
  rw [mem_singleton.mp g]
  exact mem_union_right _ (mem_insert_self _ _)

theorem strip_eq (h : links (t-s) (cell s k x) < 1) :
    strip t s x (k+1) ⊆ strip t s x k := by
  have f := links_lt h
  intro P l
  rcases mem_union.mp (strip_step _ _ _ _ l) with a|a
  · exact a
  rcases mem_insert.mp a with rfl|a
  · have e : point t s x k 0 = point t s x (k+1) 0 := by
      simpa only [point,add_zero] using f.next k (next_cell s k x).1 (next_cell s k x).2
    exact e ▸ strip_end _ _ _ _
  obtain ⟨i,u,rfl⟩ := mem_image.mp a
  have e : point t s x k 0 = point t s x k i := by
    simpa only [point,add_zero] using f.horizontal k (Nat.le_of_lt_succ (mem_range.mp u))
  exact e ▸ strip_end _ _ _ _

end
end ConjectureLab.Collatz.LinearSync
