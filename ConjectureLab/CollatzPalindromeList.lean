module

public import ConjectureLab.CollatzPalindromeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A polynomial list of possible exits with no search over the initial orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

/-- A list of position and minimum pairs. It can include spurious pairs. -/
def options (q : ℕ) : Finset (ℕ × ℕ) :=
  ((range q ×ˢ range q) ×ˢ range (scales q)).image fun z =>
    (z.1.1,candidate z.1.1 z.2 z.1.2)

def exits (q : ℕ) : Finset ℕ :=
  (options q).image fun u => orbit shortcut (q-u.1) u.2

theorem options_card (q : ℕ) : (options q).card ≤ q*q*scales q := by
  unfold options
  exact card_image_le.trans (by rw [card_product,card_product,card_range,card_range])

theorem exits_card (q : ℕ) : (exits q).card ≤ q*q*scales q :=
  card_image_le.trans (options_card q)

theorem scales_bound (q : ℕ) : scales q ≤ 16*(Nat.log 3 q+1)+3 := by
  rcases Nat.eq_zero_or_pos q with rfl|p
  · decide +kernel
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 3) q
  have l : 16*q^16 < 3^(16*(Nat.log 3 q+1)+3) := by
    rw [pow_add,mul_comm 16 (Nat.log _ _ + 1),pow_mul,mul_comm _ (3^3)]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left a.le _) (by positivity)
  exact Nat.log_lt_of_lt_pow (by positivity) l

theorem Minimal.option (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    (i,m) ∈ options q := by
  obtain ⟨w,s,l,v⟩ := h.locate p b
  exact mem_image.mpr ⟨((i,s),Nat.log 3 m),mem_product.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr b.index,mem_range.mpr l⟩,mem_range.mpr w⟩,
    Prod.ext rfl v⟩

theorem Minimal.exit_mem (h : Minimal q x) (p : 0 < x) :
    orbit shortcut q x ∈ exits q := by
  obtain ⟨i,m,b⟩ := h.bottom
  refine mem_image.mpr ⟨(i,m),h.option p b,?_⟩
  change orbit shortcut (q-i) m = _
  rw [← b.value,← shortcut_orbit_add,Nat.add_sub_of_le b.index.le]

theorem escape_large (e : InjectiveOrbit x) (L : ℕ) :
    ∃ q z i m, L < q ∧ L < m ∧ 0 < z ∧ Minimal q z ∧ Bottom q z i m ∧
      (i,m) ∈ options q ∧ ¬ReachesOne step m := by
  obtain ⟨j,f⟩ := (injectiveOrbit_iff_escape x).mp e (16*(L+1)^16+L+1)
  have p : 0 < orbit shortcut j x := by have := f j le_rfl; omega
  obtain ⟨r,u,q,h⟩ := extension p
  let y := 2^r*orbit shortcut j x
  have v : 0 < y := by unfold y; positivity
  obtain ⟨i,m,b⟩ := h.bottom
  have a := shortcut_positive v u
  have low (n : ℕ) : 16*(L+1)^16+L+1 ≤ orbit shortcut n y := by
    rcases le_total r n with l|l
    · rw [← Nat.add_sub_of_le l,shortcut_orbit_add,show orbit shortcut r y =
        orbit shortcut j x from (Partners.halves _ _).1,← shortcut_orbit_add]
      exact f _ (by omega)
    have w : y = 2^n*(2^(r-n)*orbit shortcut j x) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l]
    rw [w,(Partners.halves _ _).1]
    exact (f _ le_rfl).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have c := low (u+i)
  rw [shortcut_orbit_add,b.value] at c
  have d : L < q := by
    by_contra! l
    have s := (h.polynomial a b).1
    have w := Nat.pow_le_pow_left (show q ≤ L+1 by omega) 16
    omega
  refine ⟨q,_,i,m,d,by omega,a,h,b,h.option a b,?_⟩
  intro w
  obtain ⟨t,g⟩ := (reachesOne_iff_shortcut m).mp w
  have z := low (u+(i+t))
  rw [shortcut_orbit_add,shortcut_orbit_add,b.value,g] at z
  have : 0 < (L+1)^16 := by positivity
  omega

end
end ConjectureLab.Collatz.Palindrome
