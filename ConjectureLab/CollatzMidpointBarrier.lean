module

public import ConjectureLab.CollatzMidpointWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite row obstruction at any prescribed scale

One extra binary digit keeps every endpoint through the stated
depth odd. A large ternary factor then forces a lower bound on
the tolerance, even at starts that reach one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

theorem extra_price (run : 2^(D+1) ∣ n+1) (tri : 3^u ∣ n) (pn : 0 < n)
    (pD : 0 < D) (pu : 0 < u) :
    2*3^u < 2^(cost (u+D) (orbit shortcut D n) - D) := by
  obtain ⟨x,a⟩ := cost_spec (u+D) ((odd_endpoint run).unit pn pD)
  have c := oddSteps_le (cost (u+D) (orbit shortcut D n)) x
  rw [a.2] at c
  apply extra_time ((Nat.pow_dvd_pow 2 (by omega : D ≤ D+1)).trans run) tri pu (x := x)
  rw [Nat.sub_add_cancel (by omega : D ≤ cost (u+D) (orbit shortcut D n)),
    add_comm D u]
  exact a

theorem obstruction (run : 2^(u+d+1) ∣ n+1) (tri : 3^u ∣ n) (pn : 0 < n)
    (pu : 0 < u) (m : Row (2^k*n) d t u) : 2*3^u < 2^(u+2*k) := by
  have l := (tolerance_iff pn (odd_endpoint run) (by omega)).mp ⟨t,m⟩
  have a := (odd_endpoint run).unit pn (by omega)
  obtain ⟨x,h⟩ := cost_spec d a
  have b := oddSteps_le (cost d (orbit shortcut (u+d) n)) x
  rw [h.2] at b
  exact (extra_price run tri pn (by omega) pu).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem no_row (run : 2^(u+d+1) ∣ n+1) (tri : 3^u ∣ n) (pn : 0 < n)
    (pu : 0 < u) : ¬Row n d t u := by
  intro m
  have b := obstruction run tri pn pu (t := t) (k := 0) (by simpa using m)
  have l := Nat.pow_le_pow_left (by decide : 2 ≤ 3) u
  simp only [mul_zero,add_zero] at b
  omega

theorem no_cutoff (l B : ℕ) :
    ∃ n, B < n ∧ ReachesOne step n ∧ Window n l l ∧
      ∀ d t u, 0 < u → u+d ≤ l → ¬Row n d t u := by
  obtain ⟨n,hn,h,r,g⟩ := terminating_residue (l+1) l B
  refine ⟨n,hn,h,window ((Nat.pow_dvd_pow 2 (by omega : l ≤ l+1)).trans r) g,?_⟩
  intro d t u pu v
  exact no_row ((Nat.pow_dvd_pow 2 (by omega)).trans r)
    ((Nat.pow_dvd_pow 3 (by omega)).trans g) (by omega) pu

end
end Midpoints
end ConjectureLab.Collatz
