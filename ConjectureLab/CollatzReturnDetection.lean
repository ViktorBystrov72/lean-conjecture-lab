module

public import ConjectureLab.CollatzReturnWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The binary language on unrestricted starting values

Any sufficiently high visit gives one of the n+1 patterns. Each
occurs at arbitrarily high visits. A single orbit containing all
patterns of every length must escape.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {n x a : ℕ} {i : Slot} {b : Profile n}

theorem chain_high (p : Mark x i a) (hi : ∀ k ≤ 38*n, 8192 ≤ path x k) :
    ∃ w, Chain x a (word i) w ∧ w.length=n := by
  induction n generalizing i x a with
  | zero => exact ⟨[],.single (hi 0 le_rfl) (List.get_mem words i) p,rfl⟩
  | succ n ih =>
    obtain ⟨pos,l,r⟩ := jump_spec x
    have big : 8192 ≤ nextVisit x := hi _ (by show jumpTime x ≤ 38*(n+1); omega)
    obtain ⟨j,b,u⟩ := visit_mark.mp (r.resolve_left big.not_gt)
    have h : Hop 8192 (path x) (jumpTime x) i j a b :=
      ⟨pos,fun k le => hi k (by omega),fun k _ => path_step _ k,p,u,
        fun k pk lk => (jump_first pk lk).2⟩
    have high (k : ℕ) (le : k ≤ 38*n) : 8192 ≤ path (nextVisit x) k := by
      rw [path,nextVisit,← shortcut_orbit_add]
      exact hi _ (by omega)
    obtain ⟨w,g,e⟩ := ih u high
    exact ⟨_,.extend h g,by rw [List.length_cons,e]⟩

theorem high_profile (v : Visit x) (high : 2^20*3^(48*n+13) ≤ x) :
    actual n x ∈ binary n := by
  obtain ⟨i,a,p⟩ := visit_mark.mp v
  have low : 8192 ≤ x := (show 8192 ≤ 2^20 by decide).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans high)
  have g : Chain x a (word i) [] := .single low (List.get_mem words i) p
  have deep := large_depth (v := [word i]) ⟨_,_,rfl,g⟩ high
  have cap : 3^a ≤ x := (Nat.le_mul_of_pos_right _ (word_pos i)).trans p.range.1
  obtain ⟨w,h,l⟩ := chain_high (n := n) p (deep_high (by omega) cap)
  exact actual_mem (v := word i::w) ⟨_,_,rfl,h⟩ (by rw [List.length_cons,l]) (by omega)

theorem patterns_iff :
    b ∈ binary n ↔ ∀ B : ℕ, ∃ x > B, Visit x ∧ actual n x=b := by
  constructor
  · intro m B
    obtain ⟨_,_,_,f⟩ := realize_profile m (by decide : 0 < 1) (by decide : ¬3 ∣ 1) B
    obtain ⟨x,_,v,e,l,_⟩ := f 0
    exact ⟨x,l 0 (Nat.zero_le _),v,e.symm⟩
  · intro h
    obtain ⟨x,p,v,rfl⟩ := h (2^20*3^(48*n+13))
    exact high_profile v p.le

theorem escape_iff_patterns (x : ℕ) :
    InjectiveOrbit x ↔ ∀ n, ∀ b ∈ binary n, ∃ t, Visit (path x t) ∧ actual n (path x t)=b := by
  constructor
  · intro inj n b p
    obtain ⟨v,m,rfl⟩ := mem_image.mp p
    obtain ⟨t,h⟩ := (escape_iff_lists x).mp inj n v m
    refine ⟨t,?_,(actual_profile h (mem_catalogue m).1).symm⟩
    obtain ⟨a,c,w,_,g⟩ := h
    exact ⟨a,g.first.2.2 ▸ g.first.2.1⟩
  · intro all
    by_contra rep
    obtain ⟨B,hi⟩ := bounded_of_repeat rep
    have sub : binary (B+1) ⊆ (range (B+1)).image (actual (B+1)) := by
      intro v m
      obtain ⟨j,_,p⟩ := all _ v m
      exact mem_image.mpr ⟨path x j,mem_range.mpr (Nat.lt_succ_of_le (hi j)),p⟩
    have l := (card_le_card sub).trans card_image_le
    rw [binary_card,card_range] at l
    omega


end
end ReturnRotation
end ConjectureLab.Collatz
