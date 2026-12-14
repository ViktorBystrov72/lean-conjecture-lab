module

public import ConjectureLab.CollatzCoalescenceNewton

/-!
# Exact sources and first-visit times at the minimum weight
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset Delays Frontier

variable {L h p a k y x : ℕ}

theorem Cut.decode (c : Cut L h p) (v : a ∈ seeds L h p) :
    (x ∈ windows L (h+k) p y ∧ x%2^h = a) ↔
      x%2^h = a ∧ 3^p*(x/2^h)+orbit shortcut h a = 2^k*y := by
  have g := cover_class v (c.ready _ v) le_rfl k y
  rw [cover_full le_rfl,c.weight a v,Nat.sub_self] at g
  have b := Finset.ext_iff.mp g x
  rw [mem_filter,cylinder_mem (seeds_mem.mp v).1,c.weight a v,pow_zero,
    Nat.mod_one,Nat.mod_one,eq_self,true_and] at b
  rw [b]
  exact and_congr_right fun _ => ⟨fun w => image_of_path w,
    fun e => e.symm ▸ halves _ _⟩

theorem Cut.decode_iff (c : Cut L h p) :
    x ∈ windows L (h+k) p y ↔
      x%2^h ∈ seeds L h p ∧ orbit shortcut h x = 2^k*y := by
  have w (v : x%2^h ∈ seeds L h p) :
      x ∈ windows L (h+k) p y ↔ orbit shortcut h x = 2^k*y := by
    have f : orbit shortcut h x = 3^p*(x/2^h)+orbit shortcut h (x%2^h) := by
      conv_lhs => rw [← Nat.div_add_mod x (2^h)]
      rw [orbit_shortcut_affine,c.weight _ v]
    simpa only [f,and_true,true_and] using c.decode (x:=x) (k:=k) (y:=y) v
  refine ⟨fun a => ?_,fun ⟨v,g⟩ => (w v).mpr g⟩
  have b := a
  rw [← cover_full (le_refl p) L h k y] at b
  have v := (mem_filter.mp b).2
  exact ⟨v,(w v).mp a⟩

theorem Cut.arrivals (c : Cut L h p) :
    (Clock x (h+k+2) p ∧ ∀ i ≤ L, Arrival (x+i) (h+k+2+p)) ↔
      x%2^h ∈ seeds L h p ∧ orbit shortcut h x = 2^(k+2) := by
  rw [← windows_clock,c.decode_iff,pow_add 2 k 2]
  rfl

theorem Cut.source (c : Cut L h p) (v : a ∈ seeds L h p) :
    (x ∈ windows L (h+k) p y ∧ x%2^h = a) ↔
      (2^k*y)%3^p = orbit shortcut h a ∧ x = 2^h*(2^k*y/3^p)+a := by
  rw [c.decode v]
  have l := (seeds_mem.mp v).1
  have g : orbit shortcut h a < 3^p := by
    simpa only [c.weight a v,mul_one] using shortcut_block_lt
      (show a < 2^h*1 by simpa using l)
  constructor
  · rintro ⟨b,w⟩
    rw [← w,Nat.mul_add_mod,Nat.mod_eq_of_lt g,Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt g,add_zero,← b,Nat.div_add_mod]
    exact ⟨rfl,rfl⟩
  rintro ⟨b,rfl⟩
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt l,add_zero,← b,Nat.div_add_mod]
  exact ⟨rfl,rfl⟩

end ConjectureLab.Collatz.Coalescence
