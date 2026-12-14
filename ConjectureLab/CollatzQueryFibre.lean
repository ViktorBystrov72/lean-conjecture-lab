module

public import ConjectureLab.CollatzQueryClock
public import ConjectureLab.CollatzFluxParents

/-!
# Counting paths by their last shortcut

One and the same finite set counts first visits (target 4, followed
by two halvings) and preimages in a binary block (a ternary target
in the upper half of its band). The latter has one boundary exception.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Census

open Finset Partners Delays Blocks

variable {x y t k d : ℕ}

def fibre (k d y : ℕ) :=
  (range (2^k*y+1)).filter fun x => orbit shortcut k x = y ∧ oddSteps k x = d

def size (k d y : ℕ) := (fibre k d y).card

def parent (y : ℕ) := 2*(y/3)+1

theorem mem : x ∈ fibre k d y ↔ Path k d x y := by
  rw [fibre,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (Savings.time_bound h),h⟩⟩

theorem zero_odd (k y : ℕ) : size k 0 y = 1 := by
  have e : fibre k 0 y = {2^k*y} := by
    ext x
    rw [mem,mem_singleton]
    exact ⟨fun h => Frontier.image_of_path h,fun h => h.symm ▸ halves k y⟩
  rw [size,e,card_singleton]

theorem zero_time (d y : ℕ) : size 0 (d+1) y = 0 := by
  rw [size,card_eq_zero]
  exact eq_empty_of_forall_notMem (fun x h => by
    have a := (mem.mp h).2
    simp [oddSteps] at a)

theorem unit_of_mem (h : x ∈ fibre k (d+1) y) : ¬3 ∣ y := by
  obtain ⟨a,b⟩ := mem.mp h
  rw [← a]
  exact unit_target (by omega)

theorem multiple (h : 3 ∣ y) (k d : ℕ) : size k (d+1) y = 0 := by
  rw [size,card_eq_zero]
  exact eq_empty_of_forall_notMem (fun _ h' => unit_of_mem h' h)

theorem last_step :
    x ∈ fibre (k+1) (d+1) y ↔
      x ∈ fibre k (d+1) (2*y) ∨ (y%3=2 ∧ x ∈ fibre k d (parent y)) := by
  simp only [mem,Partners.Path]
  rw [shortcut_orbit_add k 1,oddSteps_add k 1]
  simp only [orbit,oddSteps,zero_add]
  constructor
  · rintro ⟨a,b⟩
    rcases Flux.parents a with e|⟨g,e⟩
    · exact .inl ⟨e,by rw [e] at b; simpa using b⟩
    exact .inr ⟨g,e,by rw [e,ite_eq_right (by omega)] at b; omega⟩
  rintro (⟨a,b⟩|⟨h,a,b⟩)
  · simp [a,b,(Flux.even_rule _).1]
  rw [a,b,parent,Flux.from_side h,ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

theorem expand (k d y : ℕ) :
    size (k+1) (d+1) y = size k (d+1) (2*y) +
      if y%3 = 2 then size k d (parent y) else 0 := by
  by_cases a : y%3=2
  · have e : fibre (k+1) (d+1) y = fibre k (d+1) (2*y) ∪ fibre k d (parent y) := by
      ext x
      simp only [last_step,a,true_and,mem_union]
    have h : Disjoint (fibre k (d+1) (2*y)) (fibre k d (parent y)) := by
      refine disjoint_left.mpr fun x l r => ?_
      have := (mem.mp l).2
      have := (mem.mp r).2
      omega
    rw [ite_eq_left a,size,e,card_union_of_disjoint h]
    rfl
  have e : fibre (k+1) (d+1) y = fibre k (d+1) (2*y) := by
    ext x
    simp only [last_step,a,false_and,or_false]
  rw [ite_eq_right a,add_zero,size,e]
  rfl

theorem first_visit : x ∈ fibre k d 4 ↔ Clock x (k+2) d := by
  rw [mem]
  refine ⟨fun h => from_four (Savings.path_positive (by decide) h) h,fun h => ?_⟩
  simpa only [Nat.add_sub_cancel,Nat.add_sub_cancel_left,show (2:ℕ)^2=4 by rfl]
    using h.last_even

theorem blocks (b : Blocks.Band d y) (e : y ≠ 2 ∨ x ≠ 2^(k-1)) :
    x ∈ fibre k d y ↔ 0 < x ∧ width x = k ∧ nextValue x = y := by
  rw [mem]
  constructor
  · intro h
    have z := width_of_path h b e
    exact ⟨Savings.path_positive b.2.2 h,z,by rw [nextValue,z,h.1]⟩
  rintro ⟨p,l,a⟩
  have q := path p
  rwa [a,b.read,l] at q

theorem boundary (k : ℕ) : 2^k ∈ fibre (k+1) 1 2 ∧ nextValue (2^k) ≠ 2 := by
  refine ⟨mem.mpr ?_,by rw [next_power]; decide⟩
  simpa only [mul_one] using (halves k 1).join (show Path 1 1 1 2 from ⟨rfl,rfl⟩)

end Census
end ConjectureLab.Collatz
