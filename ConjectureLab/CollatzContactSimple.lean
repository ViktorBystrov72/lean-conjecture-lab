module

public import ConjectureLab.CollatzContactLocation
public import ConjectureLab.CollatzDelayPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Simple prefixes up to the depth of the first breach
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- This source either reaches one or never repeats. A failure supplies
a genuine cycle, including its vertex and a positive return time. -/
def SimpleCase (x : ℕ) : Prop := InjectiveOrbit x ∨ ReachesOne step x

theorem alternative (p : 0 < x) (m : ¬ SimpleCase x) :
    ∃ z a, 2 < z ∧ 0 < a ∧ orbit step a z = z ∧ ¬ ReachesOne step z := by
  obtain ⟨i,t,u,q⟩ := (repeated_iff_cycle x).mp (show ¬InjectiveOrbit x from
    fun h => m (.inl h))
  let z := orbit shortcut i x
  have e : 2 < z := by
    have h := Tally.high_miss p (fun r => m (.inr r)) i
    unfold z
    omega
  have a : Path t (oddSteps t z) z z := ⟨q,rfl⟩
  obtain ⟨b,c,g⟩ := Delays.path_exact.mp a
  exact ⟨z,t+oddSteps t z,e,by omega,Delays.cycle_test e u c g⟩

theorem Breach.simple (f : Breach (B+64)) (h : Source (B+64) x)
    (m : SimpleCase x) (l : j < B+64) (p : Path t j x y) :
    Set.InjOn (fun i => orbit shortcut i x) ↑(range t) := by
  rcases m with a|a
  · exact Function.Injective.injOn a
  obtain ⟨s,d,c⟩ := Delays.exists_clock h.pos a
  have z := f.required h c
  have q : t ≤ s := by
    by_contra! e
    have v := oddSteps_mono e.le x
    rw [p.2,c.path.2] at v
    omega
  exact c.simple.mono (show (↑(range t) : Set ℕ) ⊆ ↑(range s) from
    fun _ u => mem_range.mpr ((mem_range.mp u).trans_le q))

theorem log_lower {u v : ℝ} (pu : 0 < u) (pv : 0 < v) :
    u-v ≤ log (u/v)*u := by
  have a := log_le_sub_one_of_pos (div_pos pv pu)
  rw [log_div pv.ne' pu.ne',le_sub_iff_add_le,le_div_iff₀ pu] at a
  rw [log_div pu.ne' pv.ne']
  linarith only [a]

theorem correction (px : 0 < x) (p : Path t j x y)
    (a : Set.InjOn (fun i => orbit shortcut i x) ↑(range t))
    (w : ∀ i < t, 2^k ≤ orbit shortcut i x) :
    Occupancy.scale k * (level j x-((x:ℝ)+1)) ≤ Occupancy.envelope k * level j x := by
  have b := Occupancy.adjustment a w
  have v : level j x ≤ adjusted t x := by
    rw [← p.2,level_height]
    exact (height_bounds px _).1
  have u := level_positive px j
  have g := Occupancy.scale_pos k
  calc
    _ ≤ Occupancy.scale k * (log (level j x/(x+1)) * level j x) :=
      mul_le_mul_of_nonneg_left (log_lower u (by positivity)) g.le
    _ ≤ Occupancy.scale k * (log (adjusted t x/(x+1)) * level j x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (log_le_log (by positivity) (div_le_div_of_nonneg_right v (by positivity))) u.le) g.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b u.le

theorem Breach.adjust (f : Breach (B+64)) (h : Source (B+64) x)
    (m : SimpleCase x) (l : j+4*2^k ≤ B) (p : Path t j x y) :
    Occupancy.scale k * (level j x-((x:ℝ)+1)) ≤ Occupancy.envelope k * B := by
  have a := correction h.pos p (f.simple h m (by omega) p)
    (fun i u => f.prefix h l p i u.le)
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ (Occupancy.envelope_nonneg k)
  have z := f.below
  push_cast at z
  have w : level j x ≤ level (B+64) x := level_mono x (show j ≤ B+64 by omega)
  rw [show level (B+64) x=normalized (B+64) by rw [level,h.image,normalized]] at w
  linarith only [w,z]

theorem Breach.strip (f : Breach (B+64)) (h : Source (B+64) x)
    (m : SimpleCase x) (k : ℕ) :
    Occupancy.scale k * ((B:ℝ)-x-65-4*2^k) ≤ Occupancy.envelope k * B := by
  rcases le_or_gt (4*2^k) B with l|l
  · obtain ⟨j,e⟩ : ∃ j, j+4*2^k=B := ⟨B-4*2^k,by omega⟩
    obtain ⟨t,y,r⟩ := read_exists h.pos j
    have u := f.adjust h m e.le (Frontier.path_to_odd h.pos r.1 r.2)
    have z := f.past j (by omega)
    have q : (j:ℝ)+4*2^k=B := by exact_mod_cast e
    exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [z,normalized_le h.pos j,q] :
        (B:ℝ)-x-65-4*2^k ≤ level j x-((x:ℝ)+1)) (Occupancy.scale_pos _).le) u
  have q : (B:ℝ) < 4*2^k := by exact_mod_cast l
  exact (mul_nonpos_of_nonneg_of_nonpos (Occupancy.scale_pos k).le
    (by linarith only [q,Nat.cast_nonneg (α:=ℝ) x])).trans
      (mul_nonneg (Occupancy.envelope_nonneg _) (Nat.cast_nonneg _))

end
end Contacts
end ConjectureLab.Collatz
