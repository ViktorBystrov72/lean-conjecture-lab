module

public import ConjectureLab.CollatzLinearSyncCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear synchronization time in every prescribed binary class
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

open Fusion (Run)

theorem initial_below (t D x : ℕ) : Below (starts t D x) t := by
  intro P h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simpa only [label,zero_add] using oddSteps_le t (x+i)

theorem complete (a : 2^768 ≤ n) (v : D+1 ≤ 2^n) (h : x < 2^(201*n))
    (f : Small n (width n) (starts (201*n) D x).card) :
    ∃ y < 2^horizon n, y ≡ x [MOD 2^(201*n)] ∧ Run (horizon n) y D := by
  obtain ⟨p,l⟩ := ready a
  obtain ⟨_,ξ,_,b⟩ := starts_fit h (v.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by omega : 2*(201*n)+1 ≤ 403*n)
  obtain ⟨t,u,z,k,g⟩ := merge_rows p l (starts_nonempty _ _ _) f (initial_below _ _ _)
    (ξ := ξ) (fun _ e => (b _ e).start) (fun _ e => (b _ e).stop)
  exact ⟨_,(append_lt k h).trans_le (Nat.pow_le_pow_right (by decide) u),
    Nat.ModEq.modulus_mul_add,(one_image g).next u⟩

/-- Every block uses the same time, even before the starting residue is chosen. -/
theorem uniform (a : 2^768 ≤ n) (l : b ≤ n) (u : r < 2^b) (v : D+1 ≤ 2^n) :
    ∃ y < 2^(10^22*n), y%2^b = r ∧
      ∀ x, x ≡ y [MOD 2^(10^22*n)] → Run (10^22*n) x D := by
  have p := (ready a).1
  obtain ⟨x,h,e,g⟩ := few_at (by omega : 0 < n) l u v (available a)
  obtain ⟨y,k,q,f⟩ := complete a v h g
  exact ⟨y,k,Eq.trans (q.of_dvd (pow_dvd_pow 2 (by omega))) e,fun _ w => f.congr w⟩

theorem prescribed (a : 2^768 ≤ n) (l : b ≤ n) (u : r < 2^b) (v : D+1 ≤ 2^n)
    (h : 10^22*n ≤ d) (g : 10^22*n ≤ w) :
    ∃ y < 2^(d+w), y%2^b=r ∧ ∀ x, x ≡ y [MOD 2^(d+w)] →
      Run (d+w) x D ∧ oddSteps (d+w) x = d := by
  obtain ⟨x,_,e,f⟩ := uniform a l u v
  obtain ⟨y,k,j,m⟩ := set_counts (f x (Nat.ModEq.refl _)) h g
  exact ⟨y,k,Eq.trans (j.of_dvd (pow_dvd_pow 2 (by omega))) e,m⟩

end
end ConjectureLab.Collatz.LinearSync
