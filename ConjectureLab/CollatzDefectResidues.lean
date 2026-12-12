module

public import ConjectureLab.CollatzDefectCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzTernaryBlocks

/-!
# The error at highly divisible images

For a fixed odd count, the error depends only on the restored image
modulo a power of three once sufficiently many binary digits are zero.
Distinct residues give distinct errors.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n m d t : ℕ}

theorem mod_defect (d n : ℕ) :
    orbit grow d n ≡ defect d n [MOD 3^d] := by
  rw [defect_eq d n]
  exact Nat.mul_add_mod _ _ _

theorem transfer_defect (pos : 0 < n) (low : defect d n < 2^t)
    (div : 2^t ∣ orbit grow d m)
    (same : orbit grow d n ≡ orbit grow d m [MOD 3^d]) :
    defect d m ≤ defect d n := by
  have eq := rightmost_eq d n
  have b : orbit grow d (rightmost d n) < 3^d*rightmost d n + 2^t := by
    rw [eq,defect_eq d n]
    omega
  obtain ⟨r,hr,h⟩ := path_of_small (pos.trans_le (rightmost_ge d n)) b
  obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 2 hr).trans div
  let x := orbit shortcut r (rightmost d n)
  have p : Path r d (rightmost d n) x := ⟨rfl,h⟩
  have hx : orbit grow d n = 2^r*x := eq.symm.trans (image_of_path p)
  rw [hx,hv] at same
  have mod := Nat.ModEq.cancel_left_of_coprime (Routing.pow32 d r) same
  obtain ⟨z,pz,off⟩ := transplant p mod
  apply defect_le ((image_of_path pz).trans hv.symm)
  have a := defect_eq d n
  rw [hx] at a
  rw [hv]
  omega

/-- Equality of the errors is equivalent to equality of ternary
residues once both binary divisibilities dominate the errors. -/
theorem defect_iff (pn : 0 < n) (pm : 0 < m)
    (dn : 2^t ∣ orbit grow d n) (dm : 2^t ∣ orbit grow d m)
    (ln : defect d n < 2^t) (lm : defect d m < 2^t) :
    defect d n = defect d m ↔ orbit grow d n ≡ orbit grow d m [MOD 3^d] := by
  constructor
  · intro e
    exact (mod_defect d n).trans (e.symm ▸ (mod_defect d m).symm)
  · intro h
    exact Nat.le_antisymm (transfer_defect pm lm dn h.symm) (transfer_defect pn ln dm h)

def onset (d : ℕ) := Cover.clock d + 2

theorem below_onset (pos : 0 < n) (d : ℕ) : defect d n < 2^onset d := by
  have a := (uniform_error pos d).2
  have p := Nat.two_pow_pos (Cover.clock d)
  unfold defect onset
  rw [pow_add]
  omega

/-- The finite table gives an explicit starting precision independent
of the two starts and of their binary lengths. -/
theorem stable_iff (pn : 0 < n) (pm : 0 < m)
    (dn : 2^onset d ∣ orbit grow d n) (dm : 2^onset d ∣ orbit grow d m) :
    defect d n = defect d m ↔ orbit grow d n ≡ orbit grow d m [MOD 3^d] :=
  defect_iff pn pm dn dm (below_onset pn _) (below_onset pm _)

end
end Frontier
end ConjectureLab.Collatz
