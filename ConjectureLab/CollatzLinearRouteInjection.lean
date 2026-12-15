module

public import ConjectureLab.CollatzLinearRoutePacket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging frequencies to lower endpoints and short carry words
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem compare_sum {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → ℝ) (g : β → ℝ) (i : α → β) (h : Set.InjOn i ↑S)
    (l : ∀ a ∈ S, i a ∈ T) (p : ∀ b ∈ T, 0 ≤ g b) (u : ∀ a ∈ S, f a ≤ g (i a)) :
    (∑ a ∈ S, f a) ≤ ∑ b ∈ T, g b := by
  apply (sum_le_sum u).trans
  rw [← sum_image h]
  apply sum_le_sum_of_subset_of_nonneg _ (fun b hb _ => p b hb)
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact l _ ha

def key (n : ℕ) (v u : List Bool) (y : ℕ) :=
  (ancestor n y (v++u),digits n y v)

theorem key_inj (k : u.length = j) (l : (v++u).length ≤ n) :
    Set.InjOn (key n v u)
      ↑({y ∈ active b n | trail (digits n y (v++u)) = j}) := by
  intro y hy x hx e
  obtain ⟨a,d⟩ := mem_filter.mp hy
  obtain ⟨c,g⟩ := mem_filter.mp hx
  have q := congrArg Prod.snd e
  have p := congrArg Prod.fst e
  dsimp only [key] at q p
  apply unique l (mem_active.mp a).1 (mem_active.mp c).1 _ p
  rw [(unpack k d).1,(unpack k g).1,q]

variable {F : ℕ → ℝ}

theorem packet_sum (b₀ : b ≤ n) (f : ∀ x ∈ active b n, 0 ≤ F x)
    (p : readout j = h) (l : v.length = h) (k : u.length = j) :
    (∑ y ∈ active b (n+j+h), packet (n+j+h) j h F (v++u) y) ≤
      ∑ x ∈ active b n, ∑ e ∈ words alphabet h, chargeFor n h F v j u x e := by
  have t : (v++u).length = h+j := by simp only [List.length_append,l,k]
  have a (y : ℕ) (hy : y ∈ active b (n+j+h)) :
      ancestor (n+j+h) y (v++u) ∈ active b n := by
    have e := ancestor_active (w:=v++u) (by omega) hy
    rwa [show n+j+h-(v++u).length=n by omega] at e
  let S := {y ∈ active b (n+j+h) | trail (digits (n+j+h) y (v++u)) = j}
  let g := fun q : ℕ × List ℤ => chargeFor n h F v j u q.1 q.2
  calc
    _ = ∑ y ∈ S, packet (n+j+h) j h F (v++u) y := by
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      unfold packet
      split <;> rfl
    _ ≤ ∑ q ∈ active b n ×ˢ words alphabet h, g q := by
      apply compare_sum _ _ _ (key_inj k (by omega))
      · intro y hy
        exact mem_product.mpr ⟨a y (mem_filter.mp hy).1,
          mem_words.mpr ⟨(digits_length _ _ _).trans l,digits_mem (by omega) _⟩⟩
      · intro q hq
        exact chargeFor_pos (f _ (mem_product.mp hq).1) _ _ _ _ _ _
      intro y hy
      obtain ⟨c,d⟩ := mem_filter.mp hy
      exact packet_factor l k (by rw [← p]; exact readout_pow _) (by rw [← p]; exact readout_min _)
        d (f _ (a y c))
    _ = _ := by rw [sum_product]

end
end ConjectureLab.Collatz.LinearRoute
