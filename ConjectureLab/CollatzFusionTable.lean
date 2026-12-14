module

public import ConjectureLab.CollatzFusionRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Long intervals in a single partner class

For n > 0 the class of n is full exactly when it contains intervals of
every finite length. In the full case all prescribed starting residues and
multiplicities work in one binary interval of fixed length,
arbitrarily far out. In the other case the rank bounds the length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

open Positions Frontier

variable {r c d t n X D m i k b y : ℕ}

theorem Run.quotient (p : Run t y D) (hi : i ≤ D) (l : t ≤ k) :
    (y+i)/2^k=y/2^k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨q,h⟩ := p i hi
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    (shortcut_digit_split t (y+i)).2.2,(shortcut_digit_split t y).2.2,q,h]

theorem Run.equal (p : Run t y D) (hi : i ≤ D) (l : t ≤ d) :
    orbit grow d y = orbit grow d (y+i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ((oddSteps_le _ _).trans l : oddSteps t y ≤ d)
  rw [grow_add,grow_add _ _ (y+i),p.image hi]

def Thick (n : ℕ) := ∀ D : ℕ, ∃ y, ∀ i ≤ D, Same n (y+i)

theorem save_from_interval (p : ∀ i ≤ D, Same n (y+i)) (l : 2^k ≤ D+1) :
    Saves n k := by
  let j := (y+2^k-1)/2^k
  have e : y ≤ 2^k*j ∧ 2^k*j ≤ y+D := by
    have a := Nat.div_add_mod (y+2^k-1) (2^k)
    have b₀ := Nat.two_pow_pos k
    have h := Nat.mod_lt (y+2^k-1) b₀
    unfold j
    omega
  refine saves_iff.mpr ⟨j,?_⟩
  simpa only [Nat.add_sub_of_le e.1] using p (2^k*j-y) (by omega)

theorem rank_bound (p : Rank n k) (q : ∀ i ≤ D, Same n (y+i)) :
    D+1 < 2^(k+1) :=
  lt_of_not_ge fun h => p.2 (save_from_interval q h)

/-- For every residue c, the 2^b different starts in S each give a
whole interval of D+1 partners in the binary interval with quotient X. -/
def Table (n d k X r D b : ℕ) : Prop :=
  ∀ c < 2^r, ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S,
    y%2^r=c ∧ ∀ i ≤ D, (y+i)/2^k=X ∧ orbit grow d (y+i) = orbit grow d n

def depth (r D : ℕ) := horizon (r+D) D

theorem depth_le (r D : ℕ) : r ≤ depth r D :=
  (Nat.le_add_right _ _).trans (base_le _ _)

theorem pattern (hc : c < 2^r) (D : ℕ) :
    ∃ m < 2^depth r D, m%2^r=c ∧ Run (depth r D) m D := by
  have g : 2^r ≤ 2^(r+D) := Nat.pow_le_pow_right (by decide) (by omega)
  have l : D < 2^(r+D) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m,h,e,p⟩ := runs (hc.trans_le g) l
  have q : m ≡ c [MOD 2^(r+D)] := e.trans (Nat.mod_eq_of_lt (hc.trans_le g)).symm
  have u := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (show r ≤ r+D by omega)) q
  exact ⟨m,h,Eq.trans u (Nat.mod_eq_of_lt hc),p⟩

theorem to_table (g : Family n d k X (depth r D) (depth r D) b)
    (a : depth r D ≤ k) (h : depth r D ≤ d) : Table n d k X r D b := by
  intro c hc
  obtain ⟨m,l,e,p⟩ := pattern hc D
  obtain ⟨S,size,good⟩ := g m l (oddSteps_le _ _)
  refine ⟨_,size,fun y hy => ?_⟩
  obtain ⟨f,u,w⟩ := good y hy
  have q : y ≡ m [MOD 2^depth r D] := w.trans (Nat.mod_eq_of_lt l).symm
  have v := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (depth_le r D)) q
  have run := p.congr q
  exact ⟨Eq.trans v e,fun _ hi =>
    ⟨(run.quotient hi a).trans u,(run.equal hi h).symm.trans f⟩⟩

def widthBits (r D b : ℕ) :=
  depth r D + period (depth r D) + 4 * depth r D + 6*b

theorem high_tables (pn : 0 < n) (g : Full n) (r D b B : ℕ) :
    ∃ d X, B ≤ X ∧ Table n d (widthBits r D b) X r D b := by
  obtain ⟨d,X,l,f⟩ := high_families pn g (by decide : 0 < 1)
    ((one_iff (depth r D) _).mpr le_rfl)
    (le_refl (widthBits r D b) : depth r D+period (depth r D)+4*depth r D+6*b ≤ _)
    B
  exact ⟨d+depth r D,X,l,to_table (f.later (by omega)) (by unfold widthBits; omega) (by omega)⟩

theorem full_iff_thick (pn : 0 < n) : Full n ↔ Thick n := by
  constructor
  · intro g D
    obtain ⟨d,X,_,f⟩ := high_tables pn g 0 D 0 0
    obtain ⟨S,size,h⟩ := f 0 (by decide)
    obtain ⟨y,hy⟩ := card_pos.mp (size.symm ▸ Nat.two_pow_pos 0)
    exact ⟨y,fun i hi => ⟨d,((h y hy).2 i hi).2.symm⟩⟩
  · intro p k
    obtain ⟨_,h⟩ := p (2^k)
    exact save_from_interval h (by omega)

end
end Fusion
end ConjectureLab.Collatz
