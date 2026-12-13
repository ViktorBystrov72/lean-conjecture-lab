module

public import ConjectureLab.Pack18.Replay

/-!
# Local checkpoints for the Lean kernel

A kernel equality links each new row to the preceding row. A separate
theorem validates each exported support column. Storing only the affected
row permits independent replay of small declarations, without keeping every
intermediate arithmetic expression of a complete run in memory.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

structure Certified (s : Input) (K : Nat) (m : Mark) (r : Row) : Prop where
  grid : Level K
  used : s.used m
  holds : ∀ L a, Instance s L a → Contains K (a m) r

structure Exported (s : Input) (K : Nat) (j : Mark) (v : Table) : Prop where
  used : s.used j
  holds : ∀ L a, Instance s L a → Supported K v (a j)

def initialRow (K : Nat) := (List.range K).map (initial K)
def ready (s : Input) (K : Nat) (m : Mark) : Bool := 0 < K && K ≤ 2048 && s.used m
def exportOK (K : Nat) (r : Row) (v : Table) := v.ordered K && certify K v 0 r

theorem beginRow (s : Input) (K : Nat) (m : Mark) (ok : ready s K m) :
    Certified s K m (initialRow K) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hk,hm⟩ := ok
  refine ⟨hk,hm,?_⟩
  intro L a h
  obtain ⟨j,hj⟩ := in_some_band hk.1 (h.valid m hm).chart
  exact ⟨j,initial K j,hj,by rw [initialRow,List.getElem?_map,List.getElem?_range hj.1]; rfl,
    initial_sound h hm hj⟩

theorem doubleRow (s : Input) (K : Nat) (m : Mark) (r : Row)
    (d : Certified s K m r) (ok : decide (2*K ≤ 2048) = true) :
    Certified s (2*K) m (splitRow r) := by
  refine ⟨⟨Nat.mul_pos (by decide) d.grid.1,of_decide_eq_true ok⟩,d.used,?_⟩
  intro L a h
  obtain ⟨i,ps,hi,read,b⟩ := d.holds L a h
  rcases refine_band hi with good|good
  · exact ⟨_,ps,good,(splitRow_get read).1,b⟩
  · exact ⟨_,ps,good,(splitRow_get read).2,b⟩

theorem localRow (s : Input) (K : Nat) (m : Mark) (r : Row) (d : Certified s K m r)
    (es : List Edit) (r' : Row) (run : amend (fun i => step s K i m) 0 r es = some r') :
    Certified s K m r' := by
  refine ⟨d.grid,d.used,?_⟩
  intro L a h
  exact amend_sound (fun _ hi _ _ _ => step_sound h d.used hi) (d.holds L a h) run

theorem exportRow (s : Input) (K : Nat) (m : Mark) (r : Row)
    (d : Certified s K m r) (v : Table) (ok : exportOK K r v) : Exported s K m v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨d.used,fun L p h => certify_sound a b (d.holds L p h)⟩

theorem pairRow (s : Input) (K : Nat) (m : Mark) (r : Row) (d : Certified s K m r)
    (j : Mark) (v : Table) (supply : Exported s K j v) (ne : (m != j) = true)
    (es : List Edit) (r' : Row) (run : amend (fun i => packet K i v) 0 r es = some r') :
    Certified s K m r' := by
  refine ⟨d.grid,d.used,?_⟩
  intro L a h
  have dis := h.apart m d.used j supply.used (bne_iff_ne.mp ne)
  exact amend_sound (fun _ hi => packet_sound d.grid hi (supply.holds L a h) dis)
    (d.holds L a h) run

theorem lastRow (s : Input) (K : Nat) (m : Mark) (r : Row) (d : Certified s K m r)
    (dead : r.all List.isEmpty) : Impossible s := by
  intro L a h
  obtain ⟨i,ps,_,read,b⟩ := d.holds L a h
  exact b.1 (List.isEmpty_iff.mp (List.all_eq_true.mp dead _ (List.mem_of_getElem? read)))

end ConjectureLab.Pack18.Clip
