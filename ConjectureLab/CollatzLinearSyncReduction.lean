module

public import ConjectureLab.CollatzLinearSyncInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common merger for a finite family of affine rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {R : Row} {ξ : ℝ}

theorem low_merge (p : 1024 ≤ n) (l : width n ≤ n) (s : S.Nonempty)
    (q : Small n (width n) M) (c : S.card ≤ M) (a : Below S (50000*n)) (f : Valid S ξ)
    (v : total S ξ ≤ 102*M) :
    ∃ t ≤ steps n+n, ∃ z < 2^t, (act S t z).card ≤ 1 := by
  obtain ⟨R,r⟩ := top_exists s
  have b := wide n
  have e := q.mono c
  have h : Plan (horizon n) (width n) n (50000*n) S R ξ :=
    ⟨limits n,b.2,r,f,a,room e b.1 l,by
      rw [value,initial_zero a r e l,zero_add]
      have j : (S.card:ℝ) ≤ M := Nat.cast_le.mpr c
      exact (add_le_add v (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left j (by positivity)) (by positivity))).trans_lt
          (small_bill p q b.1)⟩
  obtain ⟨t,u,w⟩ := h.merge
  exact ⟨t,u.trans (Nat.add_le_add_left (e.bounds b.1).2.1 _),w⟩

theorem merge_rows (p : 1024 ≤ n) (l : width n ≤ n) (s : S.Nonempty)
    (q : Small n (width n) S.card) (a : Below S (201*n)) (f : Valid S ξ)
    (b : ∀ P ∈ S, residual ξ P ≤ 2^(403*n)) :
    ∃ t, 201*n+t ≤ horizon n ∧ ∃ z < 2^t, (act S t z).card ≤ 1 := by
  obtain ⟨y,m,w⟩ := smooth s f b
  let r := 100*(403*n)
  let A := act S r y
  have d : A.Nonempty := by obtain ⟨P,e⟩ := s; exact ⟨_,act_mem e _ _⟩
  have g : Below A (50000*n) := by
    intro P e
    exact (a.act r y P e).trans (by unfold r; omega)
  obtain ⟨t,o,v,x,h⟩ := low_merge p l d q (act_size S r y) g (f.act r y) w
  refine ⟨r+t,?_,_,append_lt x m,by rw [act_add]; exact h⟩
  unfold steps half at o
  unfold r horizon
  omega

end
end ConjectureLab.Collatz.LinearSync
