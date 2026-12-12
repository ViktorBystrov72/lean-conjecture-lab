module

public import ConjectureLab.CollatzNegativeTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# When do the real and 2-adic values of a Bernstein word agree?

Assume the real series converges. A single rational number realizes
both limits if and only if the binary word is eventually periodic.
No conclusion about rationality in one completion alone is made.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein

/-- The residues of the series agree with -a/d at all binary precisions
when d is odd. The cross-multiplication also makes sense for any d. -/
def NegativeResidues (w : Word) (a d : ℕ) : Prop :=
  ∀ t, 3 ^ ones w t * a ≡ d * offset w t [MOD 2 ^ t]

/-- Both completions give the same rational number. The real limit
is nonpositive, so we use unsigned magnitudes. -/
def CommonValue (w : Word) (x : ℝ) : Prop :=
  ∃ a d : ℕ, d % 2 = 1 ∧ (d : ℝ) * x = -(a : ℝ) ∧ NegativeResidues w a d

variable {w : Word} {x : ℝ}

theorem HasValue.nonpos (conv : HasValue w x) : x ≤ 0 := by
  simpa [value, offset] using (antitone_value w).le_of_tendsto conv 0

theorem OddDen.magnitudes (rat : OddDen x) (hx : x ≤ 0) :
    ∃ a d : ℕ, d % 2 = 1 ∧ (d : ℝ) * x = -(a : ℝ) := by
  obtain ⟨d, a, ⟨r, hr⟩, eq⟩ := rat
  refine ⟨a.natAbs, d.natAbs, by omega, ?_⟩
  have cast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [cast, cast, ← eq, abs_mul, abs_of_nonpos hx, mul_neg, neg_neg]

theorem NegativeResidues.lattice {a d : ℕ} (bits : NegativeResidues w a d)
    (conv : HasValue w x) (eq : (d : ℝ) * x = -(a : ℝ)) :
    ∃ y : ℕ → ℕ, ∀ i, (y i : ℝ) = -(d : ℝ) * follow w i x := by
  have each (i : ℕ) : ∃ r : ℕ, (r : ℝ) = -(d : ℝ) * follow w i x := by
    have le : d * offset w i ≤ 3 ^ ones w i * a := by
      have hi := mul_le_mul_of_nonneg_left ((antitone_value w).le_of_tendsto conv i)
        (Nat.cast_nonneg (α := ℝ) d)
      rw [value, eq] at hi
      field_simp at hi
      have re : (d : ℝ) * offset w i ≤ 3 ^ ones w i * (a : ℝ) := by linarith
      exact_mod_cast re
    obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' le).mp (bits i).symm
    have clear : (3 : ℝ) ^ ones w i * a =
        d * (offset w i : ℝ) + 2 ^ i * (r : ℝ) := by
      exact_mod_cast (show 3 ^ ones w i * a = d * offset w i + 2 ^ i * r by omega)
    refine ⟨r, ?_⟩
    rw [follow]
    field_simp
    linarith [congrArg (fun z : ℝ => 3 ^ ones w i * z) eq]
  choose y hy using each
  exact ⟨y, hy⟩

theorem Aperiodic.no_commonValue (aper : Aperiodic w) (conv : HasValue w x) :
    ¬CommonValue w x := by
  rintro ⟨a, d, odd, eq, bits⟩
  obtain ⟨y, scaled⟩ := bits.lattice conv eq
  exact aper.no_lattice conv (by omega : 0 < d) scaled

theorem oddDen_of_periodic (conv : HasValue w x) (periodic : ¬Aperiodic w) :
    ∀ t, OddDen (follow w t x) := by
  unfold Aperiodic at periodic
  push Not at periodic
  obtain ⟨i, j, lt, same⟩ := periodic
  intro t
  apply oddDen_of_collision (w := drop t w) lt
  have eq : drop i (drop t w) = drop j (drop t w) := by
    rw [drop_add, drop_add, Nat.add_comm t i, Nat.add_comm t j, ← drop_add, ← drop_add, same]
  have left := (conv.tail t).tail i
  rw [eq] at left
  exact tendsto_nhds_unique left ((conv.tail t).tail j)

theorem commonValue_of_oddDen (conv : HasValue w x)
    (all : ∀ i, OddDen (follow w i x)) : CommonValue w x := by
  have initial : OddDen x := by simpa [follow, ones, offset] using all 0
  obtain ⟨a, d, odd, eq⟩ := initial.magnitudes conv.nonpos
  refine ⟨a, d, odd, eq, fun t => ?_⟩
  obtain ⟨b, e, he, eb⟩ := (all t).magnitudes (conv.tail t).nonpos
  have rel : e * (3 ^ ones w t * a) = 2 ^ t * (b * d) + e * (d * offset w t) := by
    have re : (e : ℝ) * (3 ^ ones w t * (a : ℝ)) =
        2 ^ t * ((b : ℝ) * d) + e * (d * (offset w t : ℝ)) := by
      rw [show (a : ℝ) = -(d * x) by linarith, show (b : ℝ) = -(e * follow w t x) by linarith,
        follow]
      field_simp
      ring
    exact_mod_cast re
  have cop : Nat.Coprime (2 ^ t) e :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr he)).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime cop
  rw [rel]
  exact Nat.ModEq.add_right _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    |>.trans (by rw [zero_add])

/-- With real convergence assumed, rational agreement between the two
completions is equivalent to eventual periodicity of the word. -/
theorem commonValue_iff_periodic (conv : HasValue w x) :
    CommonValue w x ↔ ¬Aperiodic w :=
  ⟨fun both aper => aper.no_commonValue conv both,
    fun periodic => commonValue_of_oddDen conv (oddDen_of_periodic conv periodic)⟩

theorem oddDen_iff_periodic (conv : HasValue w x) :
    (∀ i, OddDen (follow w i x)) ↔ ¬Aperiodic w :=
  ⟨fun h => (commonValue_iff_periodic conv).mp (commonValue_of_oddDen conv h),
    oddDen_of_periodic conv⟩


theorem oddDen_of_later {i j : ℕ} (le : i ≤ j)
    (rat : OddDen (follow w j x)) : OddDen (follow w i x) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [follow_add] at rat
  obtain ⟨a, b, odd, eq⟩ := rat
  have three : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  refine ⟨a * 3 ^ ones (drop i w) t, 2 ^ t * b - a * offset (drop i w) t,
    odd.mul three.pow, ?_⟩
  simp only [follow] at eq
  field_simp at eq
  push_cast
  simp only [follow]
  field_simp
  linarith

/-- Aperiodic convergent words must eventually leave the rationals
with odd denominators for good, even when their real limit is rational. -/
theorem Aperiodic.eventually_not_oddDen (aper : Aperiodic w) (conv : HasValue w x) :
    ∃ N : ℕ, ∀ i ≥ N, ¬OddDen (follow w i x) := by
  by_contra! often
  apply (oddDen_iff_periodic conv).mp _ aper
  intro i
  obtain ⟨j, ij, rat⟩ := often i
  exact oddDen_of_later ij rat

end Bernstein
end ConjectureLab.Collatz
