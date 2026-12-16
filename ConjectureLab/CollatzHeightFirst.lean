module

public import ConjectureLab.CollatzHeightJump
public import ConjectureLab.CollatzHeightMiss

/-!
# Early growth from a counterexample or cycle minimum

The kernel checks a finite recursion on the 75 low bits. No measured
verification prefix is needed for the statement about a forward minimum.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Contacts

variable {x k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Jump.checked : Jump.scan 12 5 75 0 1 0 1 0 = true := by decide +kernel

/-- No descent at any time forces an odd excursion by ordinary step 121. -/
theorem early_height (h : 2^71 ≤ x) (w : x < 2^75) (v : ∀ i, x ≤ orbit step i x) :
    ∃ i ≤ 121, orbit step i x % 2 = 1 ∧ 12*x < 5*orbit step i x :=
  Jump.rise Jump.checked h w v

theorem least_height (b : LeastMiss x) (h : 2^71 ≤ x) (w : x < 2^75) :
    ∃ i ≤ 121, orbit step i x % 2 = 1 ∧ 12*x < 5*orbit step i x :=
  early_height h w (fun i => (least_verified b).high b.pos b.miss i i le_rfl)

/-- The time starts at a minimum and can wrap around the given segment. -/
theorem High.early_height (h : High (2^71) x k) (p : 0 < k) (l : k ≤ 10^12)
    (e : orbit step k x = x) :
    ∃ i < k, let m := orbit step i x
             m%2 = 1 ∧ High m x k ∧ m < 2^75 ∧
             ∃ j ≤ 121, orbit step j m % 2 = 1 ∧ 12*m < 5*orbit step j m := by
  obtain ⟨i,u,o,f,w,_⟩ := h.excursions p l e
  refine ⟨i,u,o,f,w,Returns.early_height (h i u.le) w (fun t => ?_)⟩
  rw [← travel]
  obtain ⟨j,q,g⟩ := lap_reduce p e (i+t)
  exact g ▸ f j q.le

end ConjectureLab.Collatz.Returns
