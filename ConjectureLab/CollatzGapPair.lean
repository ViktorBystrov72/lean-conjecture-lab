module

public import ConjectureLab.CollatzCoalescenceVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribing later low bits while keeping two positive starts adjacent
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

variable {t a h g x z : ℕ}

/-- After t shortcuts the left start has h more odd inputs.
The signed difference on the common scale is 3^h w - z = g. -/
def Pair (t a h g : ℕ) : Prop :=
  ∃ x z w, 0 < x ∧ Path t (a+h) x z ∧ Path t a (x+1) w ∧ z+g=3^h*w

theorem start : Pair 0 0 0 1 :=
  ⟨1,1,2,by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem shift (p : Path t a x z) (j : ℕ) :
    Path t a (2^t*j+x) (3^a*j+z) := by
  unfold Partners.Path
  rw [orbit_shortcut_affine,oddSteps_affine,p.1,p.2]
  exact ⟨rfl,rfl⟩

theorem align (a z s r : ℕ) : ∃ j q, 3^a*j+z = 2^s*q+r := by
  have c : Nat.Coprime (3^a) (2^s) := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨n,b,f⟩ := Nat.chineseRemainder c z r
  let N := n + 3^a*2^s*(z+r)
  have l : z+r ≤ N :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^a*2^s)).trans (Nat.le_add_left _ _)
  have u : z ≡ N [MOD 3^a] := by
    apply b.symm.trans
    unfold N Nat.ModEq
    rw [mul_assoc,Nat.add_mul_mod_self_left]
  have v : r ≡ N [MOD 2^s] := by
    apply f.symm.trans
    unfold N Nat.ModEq
    rw [mul_comm (3^a),mul_assoc,Nat.add_mul_mod_self_left]
  obtain ⟨j,jh⟩ := (Nat.modEq_iff_dvd' (by omega : z ≤ N)).mp u
  obtain ⟨q,qh⟩ := (Nat.modEq_iff_dvd' (by omega : r ≤ N)).mp v
  exact ⟨j,q,by omega⟩

theorem Pair.choose (p : Pair t a h g) (s r : ℕ) :
    ∃ x z w q, 0 < x ∧ Path t (a+h) x z ∧ Path t a (x+1) w ∧
      z+g=3^h*w ∧ z=2^s*q+r := by
  obtain ⟨x,z,w,l,f,k,e⟩ := p
  obtain ⟨j,q,b⟩ := align (a+h) z s r
  refine ⟨2^t*j+x,_,_,q,by omega,shift f j,by rw [add_assoc]; exact shift k j,?_,b⟩
  rw [add_assoc,e,pow_add]
  ring

end
end ConjectureLab.Collatz.LongGap
