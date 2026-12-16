module

public import ConjectureLab.CollatzDigitGaps
public import ConjectureLab.CollatzDigitErrors
import Mathlib.Tactic.Positivity

/-!
# A power saving for the domain of an eventually correct partial reader

For each state either the number of inputs has an exponential deficit
in digit length, or all residues occur with a dilation comparison.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset Partners Fusion
open scoped Classical
noncomputable section

variable {σ τ : Type*} {s : ℕ → σ} {c : σ}
variable {b H J m a e r u N : ℕ}

private def block (s : ℕ → σ) (c : σ) (p A : ℕ) : Finset ℕ :=
  (range A).filter fun i => s (p*A+i) = c

private theorem cut (p D A : ℕ) (h : 0 < D) (v : a < H) (bad : c ∉ rows s D (p*H+a))
    (bd : ∀ q, (block s c q D).card ≤ A) :
    (block s c p (H*D)).card ≤ (H-1)*A := by
  let f (i : ℕ) := (block s c (p*H+i) D).image fun j => i*D+j
  have inc : block s c p (H*D) ⊆ ((range H).erase a).biUnion f := by
    intro x hx
    obtain ⟨l,w⟩ := mem_filter.mp hx
    have b := (Nat.div_lt_iff_lt_mul h).mpr (mem_range.mp l)
    have k : s ((p*H+x/D)*D+x%D) = c := by
      rwa [add_mul,mul_assoc,Nat.add_assoc,Nat.div_add_mod' x D]
    have n : x/D ≠ a := by
      intro q
      rw [q] at k
      exact bad (mem_rows.mpr ⟨_,Nat.mod_lt _ h,k⟩)
    refine mem_biUnion.mpr ⟨x/D,mem_erase.mpr ⟨n,mem_range.mpr b⟩,?_⟩
    exact mem_image.mpr ⟨x%D,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h),k⟩,
      Nat.div_add_mod' _ _⟩
  have d : ∀ i ∈ (range H).erase a, (f i).card ≤ A :=
    fun _ _ => card_image_le.trans (bd _)
  have y := (card_le_card inc).trans (card_biUnion_le_card_mul _ f A d)
  rwa [card_erase_of_mem (mem_range.mpr v),card_range] at y

/-- A geometric counting bound at a geometric sequence of cutoffs.
In particular the total count through X is O(X^α) for some α < 1. -/
def Thin (s : ℕ → σ) (c : σ) : Prop :=
  ∃ J H : ℕ, 0 < J ∧ 1 < H ∧ ∀ n : ℕ,
    ((range (H^n*J)).filter fun x => s x = c).card ≤ (H-1)^n*J

theorem Reader.thin [Finite σ] (h : Reader b s) (v : 1 < b) (bad : ¬Recurrent s c) :
    Thin s c := by
  obtain ⟨J,H,a,m,f⟩ := h.gap v bad
  have bp : 0 < H := by omega
  have g (n p : ℕ) : (block s c p (H^n*J)).card ≤ (H-1)^n*J := by
    induction n generalizing p with
    | zero =>
      rw [pow_zero,pow_zero]
      exact (card_le_card (filter_subset _ _)).trans (card_range _).le
    | succ n ih =>
      obtain ⟨i,l,t⟩ := f p
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc (H-1)]
      exact cut p _ _ (by positivity) l (t n) (fun q => ih q)
  exact ⟨J,H,a,m,fun n => by simpa [block] using g n 0⟩

theorem Recurrent.universal (q : Recurrent s c) (hm : 0 < m) :
    ∃ K > 0, Universal s c m K := by
  obtain ⟨_,_,_,_,e,g,f⟩ := q
  exact f.universal e g hm

theorem Recurrent.frequent (q : Recurrent s c) (hm : 0 < m) :
    ∃ C > 0, Frequent s c m C := by
  obtain ⟨_,e,g⟩ := q.universal hm
  exact g.frequent e

theorem Reader.dichotomy [Finite σ] (h : Reader b s) (v : 1 < b) (c : σ) :
    Thin s c ∨ Recurrent s c := or_iff_not_imp_right.mpr (h.thin v)

/-- A state whose answer is eventually right, even just on the promised
domain of converging starts, has a power saving in its input count. -/
theorem Reader.thin_if_correct [Finite σ] (p : Reader b s) (hb : 1 < b)
    (out : σ → τ) (g : ℕ → ℕ → τ)
    (hr : r < m) (hu : u < m) (ha : a < m) (he : e < m) (ne : g r u ≠ g a e)
    (correct : ∀ y ≥ N, s y = c → ∀ t d, First t d y 1 → out c = g (t%m) (d%m)) :
    Thin s c := by
  apply p.thin hb
  intro q
  obtain ⟨_,_,w⟩ := q.universal (show 0 < m by omega)
  have l : ¬3 ∣ 2^N := fun h =>
    (show ¬3 ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow h)
  have z : ReachesOne step (2^N) := (reachesOne_iff_shortcut _).mpr
    ⟨N,by simpa using (halves N 1).1⟩
  have y (i j : ℕ) (h : i < m) (f : j < m) : out c = g i j := by
    obtain ⟨x,b,_,o,⟨t,d,k,rfl,rfl⟩,_⟩ := w.transfer l z h f
    exact correct x (Nat.lt_two_pow_self.trans b).le o t d k
  exact ne ((y r u hr hu).symm.trans (y a e ha he))

end
end ConjectureLab.Collatz.Digit
