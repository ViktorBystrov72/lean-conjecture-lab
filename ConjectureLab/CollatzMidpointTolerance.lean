module

public import ConjectureLab.CollatzMidpointDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least symmetric price tolerance

Use index j for radius j+1, omitting the trivial displacement.
The tolerance is the least number of initial halvings that allows
some time spacing. The row depth is unrestricted.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem Close.mono (a : Close n k u) (l : k ≤ r) : Close n r u := by
  obtain ⟨p,d,i,y,h,b⟩ := a
  exact ⟨p,d,i,y,h,by omega⟩

theorem tolerance_exists (n j : ℕ) : ∃ k, 0 < n → Close n k (j+1) := by
  by_cases pn : 0 < n
  · obtain ⟨i,y,h⟩ := read_exists pn (j+1+0)
    exact ⟨cost 0 y + cost (j+1+(j+1+0)) y,fun _ =>
      ⟨Nat.succ_pos _,0,i,y,h,by omega⟩⟩
  exact ⟨0,fun h => False.elim (pn h)⟩

open Classical in
def delay (n j : ℕ) : ℕ := Nat.find (tolerance_exists n j)

theorem delay_iff (pn : 0 < n) : delay n j ≤ k ↔ Close n k (j+1) := by
  classical
  exact ⟨fun l => (Nat.find_spec (tolerance_exists n j) pn).mono l,
    fun h => Nat.find_min' (tolerance_exists n j) fun _ => h⟩

theorem delay_zero_iff (pn : 0 < n) :
    delay n j = 0 ↔ ∃ t, Match n t (j+1) := by
  rw [← Nat.le_zero,delay_iff pn,close_iff pn,pow_zero,one_mul]
  exact and_iff_right (Nat.succ_pos _)

theorem delay_count (pn : 0 < n) (inj : InjectiveOrbit n)
    (h : 1 ≤ (B:ℝ)*survival n) {S : Finset ℕ} (a : ∀ j ∈ S, delay n j ≤ k) :
    S.card^20 ≤ 12^20*(2^k*B)^19 := by
  rw [← card_image_of_injective S Nat.succ_injective]
  apply close_count pn inj h
  intro u hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact (delay_iff pn).mp (a j hj)

theorem delay_growth (pn : 0 < n) :
    InjectiveOrbit n ↔ Tendsto (delay n) atTop atTop := by
  constructor
  · intro inj
    apply tendsto_atTop.mpr
    intro k
    obtain ⟨B,h⟩ := (escape_iff_close pn k).mp inj
    filter_upwards [eventually_ge_atTop B] with j l
    by_contra! bad
    have := h _ ((delay_iff pn).mp bad.le)
    omega
  intro f
  obtain ⟨B,h⟩ := eventually_atTop.mp (tendsto_atTop.mp f 1)
  apply (escape_iff_close pn 0).mpr
  refine ⟨B,fun u a => ?_⟩
  have p := a.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have b := (delay_iff pn).mpr a
  by_contra! l
  have := h j (by omega)
  omega

end
end Midpoints
end ConjectureLab.Collatz
