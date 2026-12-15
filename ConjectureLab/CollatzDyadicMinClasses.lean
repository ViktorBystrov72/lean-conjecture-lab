module

public import ConjectureLab.CollatzDyadicMinCode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All odd starts with no dyadic drop at a fixed depth
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

def term (d v i : ℕ) := 2^(clock d v+1)*i+seed d v

theorem code_bounds (h : 0 < d) (u : v ∈ units d) :
    d ≤ clock d v ∧ clock d v ≤ 4*d ∧ seed d v < 2^(clock d v+1) := by
  have a := code h u
  have p := a.time (anchor_odd d v)
  refine ⟨p.1,p.2,?_⟩
  rw [pow_succ',← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),a.block]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (anchor_lt (mem_range.mp (mem_filter.mp u).1))

theorem term_optimal (h : 0 < d) (u : v ∈ units d) (i : ℕ) :
    Optimal d (clock d v) (term d v i) (3^d*(2*i)+anchor d v) := by
  rw [term,pow_succ,mul_assoc]
  exact (transfer (h.trans_le (code_bounds h u).1)).mpr (code h u)

theorem term_read (h : 0 < d) (u : v ∈ units d) (i : ℕ) :
    Read d (term d v i) (clock d v) (3^d*(2*i)+anchor d v) := by
  refine ⟨image_of_path (term_optimal h u i).path,?_⟩
  rw [← mul_assoc,mul_comm (3^d),mul_assoc]
  have := anchor_odd d v
  omega

theorem term_nodrop (h : 0 < d) (u : v ∈ units d) (i : ℕ) :
    ¬2 ∣ term d v i ∧ ¬Drop d (term d v i) := by
  have a := term_optimal h u i
  exact ⟨a.odd,(optimal_iff a.odd (term_read h u i)).mp a⟩

theorem classes (h : 0 < d) :
    (¬2 ∣ x ∧ ¬Drop d x) ↔ ∃ v ∈ units d, ∃ i, x = term d v i := by
  constructor
  · rintro ⟨o,b⟩
    have px : 0 < x := by omega
    obtain ⟨t,z,r⟩ := read_exists px d
    have u := unit_residue h (r.unit px h)
    have a := (optimal_iff o r).mpr b
    obtain ⟨i,e⟩ := decompose r.2 d
    exact ⟨_,u,i,(a.unique (e.symm ▸ term_optimal h u i)).2⟩
  rintro ⟨v,u,i,rfl⟩
  exact term_nodrop h u i

theorem disjoint (h : 0 < d) (u : v ∈ units d) (b : w ∈ units d)
    (e : term d v i = term d w j) : v = w ∧ i = j := by
  have a := term_read h u i
  have c := term_read h b j
  have eq := a.1.symm.trans ((congrArg (orbit grow d) e).trans c.1)
  have l := (odd_pow_unique a.2 c.2 eq).2
  have m := congrArg (· % 3^d) l
  rw [Nat.mul_add_mod,Nat.mul_add_mod,anchor_mod (mem_range.mp (mem_filter.mp u).1),
    anchor_mod (mem_range.mp (mem_filter.mp b).1)] at m
  subst w
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel e)⟩

end
end ConjectureLab.Collatz.DyadicMin
