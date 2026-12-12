module

public import ConjectureLab.CollatzCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# How far apart must the odd states be?

Write m for any lower bound on the odd states of a lap.
Noncoprime shortcut and odd counts force an odd state at least
9 m + 2. In a larger range all inversions have explicit witnesses.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

variable {n p x y q c m M : ℕ}

/-- Both bounds apply only to the odd vertices of the shortcut cycle. -/
def OddBand (n p m M : ℕ) : Prop :=
  ∀ x ∈ vertices n p, x % 2 = 1 → m ≤ x ∧ x ≤ M

theorem Lap.top (h : Lap n p) (band : OddBand n p m M) (hy : y ∈ vertices n p) :
    2*y ≤ 3*M+1 := by
  obtain ⟨z, hz, hi⟩ := exists_max_image (vertices n p) id ⟨y, hy⟩
  have top (w : ℕ) (hw : w ∈ vertices n p) : w ≤ z := hi w hw
  have zpos := h.vertex_pos hz
  obtain ⟨w, hw, step⟩ := h.parent hz
  have cap := top w hw
  have cmp := top y hy
  rcases Nat.mod_two_eq_zero_or_one w with ev | odd
  · simp [shortcut, ev] at step
    omega
  · have := (band w hw odd).2
    simp [shortcut, odd] at step
    omega

/-- Before an even vertex 9x+1 in the tight band the two forced
doublings or their odd alternatives would exceed the cap. -/
private theorem no_first (h : Lap n p) (band : OddBand n p m M)
    (small : M < 16*x+1) (hit : 9*x+1 ∈ vertices n p) : False := by
  obtain ⟨a, ha, ta⟩ := h.parent hit
  obtain ⟨b, hb, tb⟩ := h.parent ha
  obtain ⟨d, hd, td⟩ := h.parent hb
  obtain ⟨e, he, te⟩ := h.parent hd
  have cb := h.top band hb
  have ce := h.top band he
  have ea : a = 18*x+2 := by rw [shortcut] at ta; split at ta <;> omega
  have eb : b = 12*x+1 := by rw [shortcut] at tb; split at tb <;> omega
  have ed : d = 24*x+2 := by rw [shortcut] at td; split at td <;> omega
  have ee : e = 16*x+1 := by rw [shortcut] at te; split at te <;> omega
  have := (band e he (by omega)).2
  omega

private theorem before_second (h : Lap n p) (band : OddBand n p m M)
    (small : M < 16*x+1) (hit : 9*x+2 ∈ vertices n p) :
    8*x+1 ∈ vertices n p := by
  obtain ⟨a, ha, ta⟩ := h.parent hit
  obtain ⟨b, hb, tb⟩ := h.parent ha
  obtain ⟨d, hd, td⟩ := h.parent hb
  have cb := h.top band hb
  have cd := h.top band hd
  have ea : a = 6*x+1 := by
    rw [shortcut] at ta tb
    split at ta <;> split at tb <;> omega
  have eb : b = 12*x+2 := by rw [shortcut] at tb; split at tb <;> omega
  have ed : d = 8*x+1 := by rw [shortcut] at td; split at td <;> omega
  exact ed ▸ hd

theorem Lap.mark_band (h : Lap n p) (band : OddBand n p m M)
    (small : M < 16*m+1) (hx : x ∈ vertices n p) (hy : y ∈ vertices n p)
    (mark : Mark x y) :
    y = 9*x+2 ∧ x % 6 = 5 ∧ 8*x+1 ∈ vertices n p ∧ 9*x+2 ≤ M := by
  have odd := mark.1
  have pos := h.vertex_pos hx
  have low := (band x hx odd).1
  have cap := h.top band hy
  rcases mark.nine with one | two | large
  · exact (no_first h band (by omega : M < 16*x+1) (one ▸ hy)).elim
  · subst y
    have before := before_second h band (by omega : M < 16*x+1) hy
    have unit := h.unit_three before
    have unit' := h.unit_three hx
    refine ⟨rfl, ?_, before, (band _ hy (by omega)).2⟩
    have one : x ≠ 6*(x/6)+1 := fun e => unit ⟨16*(x/6)+3, by omega⟩
    have three : x ≠ 6*(x/6)+3 := fun e => unit' ⟨2*(x/6)+1, by omega⟩
    omega
  · omega

/-- In a tighter band, 3(9x+2)+1 cannot have 2-adic valuation one. -/
theorem Lap.mark_tight (h : Lap n p) (band : OddBand n p m M)
    (small : 2*M < 27*m+7) (hx : x ∈ vertices n p) (hy : y ∈ vertices n p)
    (mark : Mark x y) :
    y = 9*x+2 ∧ x % 12 = 11 ∧ 8*x+1 ∈ vertices n p ∧ 9*x+2 ≤ M := by
  have odd := mark.1
  have low := (band x hx odd).1
  have pos := h.vertex_pos hx
  have top := h.top band hy
  have bound9 : 9*x < y := by rcases mark.nine with a | b | d <;> omega
  obtain ⟨rfl, five, before, bound⟩ := h.mark_band band (by omega) hx hy mark
  refine ⟨rfl, ?_, before, bound⟩
  have step := h.after hy
  by_contra! bad
  have odd' : shortcut (9*x+2) % 2 = 1 := by
    rw [shortcut]
    split <;> omega
  have := (band _ step odd').2
  rw [shortcut] at this
  split at this <;> omega


/-- In a band of odd ratio at most nine, even the first possible
exception to the global phase order cannot occur. -/
theorem Lap.narrow_order (h : Lap n p) (band : OddBand n p m M)
    (small : M < 9*m+2) (hq : 0 < q) (short : q < p) (c : ℕ) :
    (oddSteps p n * q < c*p ∧
      ∀ x ∈ vertices n p, 3^oddSteps q x * x < 3^c * orbit shortcut q x) ∨
    (c*p < oddSteps p n * q ∧
      ∀ x ∈ vertices n p, 3^c * orbit shortcut q x < 3^oddSteps q x * x) := by
  apply h.phase_order hq short
  intro x hx cut
  have low := (band x hx cut.mark.1).1
  have high := (h.mark_tight band (by omega) hx (h.forward hx q) cut.mark).2.2.2
  omega


theorem Lap.divisor_crossing {d r s : ℕ} (h : Lap n p)
    (hp : p = d*r) (hu : oddSteps p n = d*s) {i : ℕ} (pos : 0 < i) (lt : i < d) :
    ∃ x ∈ vertices n p, Crossing (i*r) (i*s) x := by
  have rp : 0 < r := Nat.pos_of_mul_pos_left (hp ▸ h.long : 0 < d*r)
  apply h.crossing (Nat.mul_pos pos rp) (hp.symm ▸ Nat.mul_lt_mul_of_pos_right lt rp)
  rw [hu, hp]
  ring

theorem Lap.narrow_coprime (h : Lap n p) (band : OddBand n p m M)
    (small : M < 9*m+2) : Nat.Coprime p (oddSteps p n) := by
  let d := Nat.gcd p (oddSteps p n)
  have pos : 0 < d := Nat.gcd_pos_of_pos_left _ h.long
  obtain ⟨r, hp⟩ := Nat.gcd_dvd_left p (oddSteps p n)
  obtain ⟨s, hu⟩ := Nat.gcd_dvd_right p (oddSteps p n)
  change p = d*r at hp
  change oddSteps p n = d*s at hu
  change d = 1
  by_contra! ne
  obtain ⟨x, hx, cut⟩ := h.divisor_crossing hp hu (by decide : 0 < 1) (by omega)
  have low := (band x hx cut.mark.1).1
  have high := (h.mark_tight band (by omega) hx (h.forward hx _) cut.mark).2.2.2
  omega


theorem Lap.offset_unique {i j : ℕ} (h : Lap n p) (hx : x ∈ vertices n p)
    (hi : i < p) (hj : j < p) (hit : orbit shortcut i x = orbit shortcut j x) : i = j := by
  obtain ⟨a, back⟩ := h.back hx
  apply h.simple (mem_range.mpr hi) (mem_range.mpr hj)
  change orbit shortcut i n = orbit shortcut j n
  rw [← back, ← shortcut_orbit_add, ← shortcut_orbit_add,
    Nat.add_comm a i, Nat.add_comm a j, shortcut_orbit_add, shortcut_orbit_add, hit]

/-- Each nonzero multiple of the reduced period below p requires its
own source x in the congruence class 11 mod 12. -/
theorem Lap.tight_spacing (h : Lap n p) (band : OddBand n p m M)
    (small : 2*M < 27*m+7) (many : 1 < Nat.gcd p (oddSteps p n)) :
    9*m+2+108*(Nat.gcd p (oddSteps p n)-2) ≤ M := by
  let d := Nat.gcd p (oddSteps p n)
  change 1 < d at many
  obtain ⟨r, hp⟩ := Nat.gcd_dvd_left p (oddSteps p n)
  obtain ⟨s, hu⟩ := Nat.gcd_dvd_right p (oddSteps p n)
  change p = d*r at hp
  change oddSteps p n = d*s at hu
  have rp : 0 < r := Nat.pos_of_mul_pos_left (hp ▸ h.long : 0 < d*r)
  have witnesses (i : ℕ) : ∃ x, i < d-1 → x ∈ vertices n p ∧ m ≤ x ∧
      x % 12 = 11 ∧ 9*x+2 ≤ M ∧ orbit shortcut ((i+1)*r) x = 9*x+2 := by
    by_cases hi : i < d-1
    · obtain ⟨x, hx, cut⟩ := h.divisor_crossing hp hu (Nat.succ_pos i) (by omega)
      obtain ⟨eq, residue, _, cap⟩ := h.mark_tight band small hx (h.forward hx _) cut.mark
      exact ⟨x, fun _ => ⟨hx, (band x hx cut.mark.1).1, residue, cap, eq⟩⟩
    exact ⟨0, fun z => (hi z).elim⟩
  choose f hf using witnesses
  let box (i : ℕ) := (f i - m)/12
  have inside : Set.MapsTo box ↑(range (d-1)) ↑(range ((M-(9*m+2))/108+1)) := by
    intro i hi
    have := hf i (mem_range.mp hi)
    apply mem_range.mpr
    unfold box
    omega
  have inj : Set.InjOn box ↑(range (d-1)) := by
    intro i hi j hj eq
    have bi := mem_range.mp hi
    have bj := mem_range.mp hj
    obtain ⟨mi, ai, ri, _, ei⟩ := hf i bi
    obtain ⟨_, aj, rj, _, ej⟩ := hf j bj
    unfold box at eq
    have same : f j = f i := by omega
    rw [same] at ej
    have ti : (i+1)*r < p := hp.symm ▸ Nat.mul_lt_mul_of_pos_right (by omega) rp
    have tj : (j+1)*r < p := hp.symm ▸ Nat.mul_lt_mul_of_pos_right (by omega) rp
    have t := h.offset_unique mi ti tj (ei.trans ej.symm)
    exact Nat.succ.inj (Nat.mul_right_cancel rp t)
  have count := card_le_card_of_injOn box inside inj
  rw [card_range, card_range] at count
  have lower := hf 0 (by omega)
  change 9*m+2+108*(d-2) ≤ M
  omega

end Periods
end ConjectureLab.Collatz
