module

public import ConjectureLab.CollatzQueryAnchors

/-!
# Disjoint copies of the entire first-visit function

Fix the length and the residue of the left endpoint modulo any
positive integer. One function then embeds all positive inputs at
once. A single pair of clock shifts works for every input, with
linear bounds on the positions of the copies.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Frontier Delays

variable {s a k M r L x y i j b t d : ℕ} {f : ℕ → ℕ}

structure Copies (L M r t d : ℕ) (f : ℕ → ℕ) : Prop where
  residue : ∀ {x}, 0 < x → f x ≡ r [MOD M]
  lower : ∀ {x}, 0 < x → x ≤ f x
  upper : ∀ {x}, 0 < x → f x+L ≤ (2^(t-2)*5)*x
  apart : ∀ {x y}, 0 < x → 0 < y → ∀ i ≤ L, ∀ j ≤ L, f x+i=f y+j → x=y
  copy : ∀ {x}, 0 < x → ∀ i ≤ L, Translation x (f x+i) t d

theorem copy_prefix (p : 0 < M) (r : ℕ) (l : a < 2^s)
    (w : Fusion.Run s a (L+(M-1))) :
    let d := oddSteps s a+1
    ∃ f, Copies L M r (s+period d+2) d f := by
  classical
  choose! g hg using (fun x (v : 0 < x) => anchor_exists l v)
  let u := fun x => offset M r (g x)
  have small (x) : u x < M := (offset_spec p r _).1
  have e (x i) (hi : i ≤ L) : u x+i ≤ L+(M-1) := by have := small x; omega
  let f := fun x => g x+u x
  refine ⟨f,fun {x} _ => (offset_spec p r (g x)).2,?_,?_,?_,?_⟩
  · intro x hx
    have h := anchor_lower l hx (hg x hx) (anchor_room _)
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (h.trans (Nat.le_add_right _ _))
  · intro x hx
    unfold f
    rw [add_assoc,Nat.add_sub_cancel]
    exact (anchor_copy l w hx (hg x hx) (e x _ le_rfl)).1
  · intro x y hx hy i hi j hj h
    unfold f at h
    rw [add_assoc,add_assoc (g y)] at h
    exact anchor_apart l w (hg x hx) (hg y hy) (e x _ hi) (e y _ hj) h
  intro x hx i hi
  unfold f
  rw [add_assoc]
  exact (anchor_copy l w hx (hg x hx) (e x _ hi)).2

theorem copies (p : 0 < M) (r L : ℕ) :
    ∃ t d f, 2 ≤ t ∧ 0 < d ∧ Copies L M r t d f := by
  obtain ⟨a,l,_,w⟩ := Fusion.pattern (by decide : 0 < 2^0) (L+(M-1))
  obtain ⟨g,h⟩ := copy_prefix p r l w
  exact ⟨_,_,g,Nat.le_add_left _ _,Nat.succ_pos _,h⟩

theorem Copies.arrivals (c : Copies L M r t d f) (p : 0 < x) (h : i ≤ L) (D : ℕ) :
    Arrival (f x+i) D ↔ ∃ N, Arrival x N ∧ D=N+(t+d) :=
  (c.copy p i h).arrivals p (by have := c.lower p; omega)

theorem Copies.inj (c : Copies L M r t d f) (p : 0 < x) (q : 0 < y)
    (e : f x=f y) : x=y :=
  c.apart p q 0 (Nat.zero_le _) 0 (Nat.zero_le _) e

theorem Copies.miss (c : Copies L M r t d f) (p : 0 < x)
    (m : ¬ReachesOne step x) (h : i ≤ L) : ¬ReachesOne step (f x+i) :=
  fun v => m ((c.copy p i h).reaches.mpr v)

theorem pair_copies : ∃ f, Copies 1 1 0 23 2 f := by
  have w : Fusion.Run 3 4 (1+(1-1)) := by
    intro i h
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact copy_prefix (by decide : 0 < 1) 0 (by decide : 4 < 2^3) (L := 1) w

end ConjectureLab.Collatz.Census
