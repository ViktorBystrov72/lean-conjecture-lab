module

public import ConjectureLab.CollatzQueryMatching

/-!
# Choosing the fibre without knowing the first visit

For a start other than a power of two, stop after its first odd input
and the following halvings. Use the odd part of the restored image,
except that a power of two stops at four. Either target is above two.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Partners Savings Delays

variable {x y z w k j d i : ℕ}

def End (y : ℕ) : Prop := 2 < y ∧ (¬2 ∣ y ∨ y=4)

theorem end_unique_le (u : End y) (v : End w) (l : k ≤ j) (e : 2^k*y=2^j*w) :
    k=j ∧ y=w := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc] at e
  have a := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  cases b with
  | zero => simpa using a
  | succ b =>
    rw [pow_succ',mul_assoc] at a
    have h := Nat.le_mul_of_pos_left w (Nat.two_pow_pos b)
    have := v.1
    have := u.2
    omega

theorem end_unique (u : End y) (v : End w) (p : Path k d x y) (q : Path j d x w) :
    k=j ∧ y=w := by
  have e := (Frontier.image_of_path p).symm.trans (Frontier.image_of_path q)
  rcases le_total k j with h|h
  · exact end_unique_le u v h e
  obtain ⟨t,a⟩ := end_unique_le v u h e.symm
  exact ⟨t.symm,a.symm⟩

theorem canonical (p : 0 < x) (b : ¬∃ t, x=2^t) :
    ∃ k y, End y ∧ x ∈ fibre k 1 y := by
  obtain ⟨k,y,e,u⟩ := read_exists p 1
  by_cases h : y=1
  · rw [h,mul_one] at e
    have c : Clock x k 1 := by
      refine ⟨p,e,fun j l s a => ?_⟩
      rw [show j=0 by omega,orbit] at a
      exact b ⟨s,a⟩
    have g := grow_lower x 1
    rw [e,pow_one] at g
    match k with
    | 0 => rw [pow_zero] at g; omega
    | 1 => rw [pow_one] at g; omega
    | k+2 => exact ⟨k,4,⟨by decide,.inr rfl⟩,first_visit.mpr c⟩
  exact ⟨k,y,⟨by omega,.inl u⟩,mem.mpr (Frontier.path_to_odd p e u)⟩

theorem pure_clock (k : ℕ) : Clock (2^k) k 0 := ⟨Nat.two_pow_pos _,rfl,by simp⟩

theorem pure_translation (h : Clock z (k+11) 2) : Translation (2^k) z 11 2 := by
  refine ⟨⟨fun _ => ⟨_,h.first.2.1⟩,fun _ => ⟨_,(pure_clock k).first.2.1⟩⟩,
    fun {t d} c => ?_⟩
  obtain ⟨a,r⟩ := c.unique (pure_clock k)
  rwa [a,r]

theorem pair_bounds (p : 0 < x) (q : 0 < z)
    (h : orbit grow 3 z = 2^11*orbit grow 1 x) : 96*x ≤ z ∧ z ≤ 304*x := by
  have a := grow_lower x 1
  have b := Minima.four_bound p 1
  have c := grow_lower z 3
  have e := Minima.four_bound q 3
  norm_num at a b c e h
  omega

theorem pair_image (p : Path k 1 x y) (q : Path (k+11) 3 z y) :
    orbit grow 3 z = 2^11*orbit grow 1 x := by
  rw [Frontier.image_of_path q,Frontier.image_of_path p,add_comm k,pow_add,mul_assoc]

theorem pure_image (h : Clock z (k+11) 2) :
    orbit grow 3 z = 2^11*orbit grow 1 (2^k) := by
  have e := h.later 1
  have g := (pure_clock k).later 1
  rw [show 3=2+1 from rfl,e,show (1:ℕ)=0+1 from rfl,g,← pow_add]
  exact congrArg (fun i : ℕ => (2:ℕ)^i) (by omega)

end ConjectureLab.Collatz.Census
