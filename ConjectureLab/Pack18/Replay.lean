module

public import ConjectureLab.Pack18.Ledger
public import ConjectureLab.Pack18.Partition

/-!
# A proof-producing clipping protocol

The producer chooses intervals, halfplanes and candidate support values.
Every operation must preserve a cell containing the actual pose. Eliminating
the last such cell of any occupied mark contradicts the scene.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

structure Job where
  owner : Mark
  edits : List Edit

inductive Event where
  | update (job : Job)
  | transfer (owner : Mark) (v : Table) (targets : List Job)
  | double

structure State where
  size : Nat
  book : Book

def initialState (k : Nat) : State := ⟨k,emptyBook k⟩

def distribute (K : Nat) (j : Mark) (v : Table) : Book → List Job → Option Book
  | b, [] => some b
  | b, d::ds =>
    if d.owner = j then none
    else (changeRow b d.owner (fun i => packet K i v) d.edits).bind fun c =>
        distribute K j v c ds

def checkSource (s : Input) (st : State) (j : Mark) (v : Table) : Bool :=
  s.used j && v.ordered st.size &&
    match st.book[j.val]? with
    | none => false
    | some r => certify st.size v 0 r

def advance (s : Input) (st : State) : Event → Option State
  | .update job =>
    (changeRow st.book job.owner (fun i => step s st.size i job.owner) job.edits).map
      (State.mk st.size)
  | .transfer j v jobs =>
    if checkSource s st j v then
      (distribute st.size j v st.book jobs).map (State.mk st.size)
    else none
  | .double =>
    if 2*st.size ≤ 2048 then some ⟨2*st.size,st.book.map splitRow⟩ else none

def replay (s : Input) : State → List Event → Option State
  | st, [] => some st
  | st, e::es => (advance s st e).bind fun next => replay s next es

def Represents (s : Input) (a : Mark → Pose) (st : State) :=
  Level st.size ∧ Describes s st.size a st.book

variable {K : Nat} {s : Input} {L : ℝ} {a : Mark → Pose} {j : Mark} {v : Table}
  {b c : Book} {jobs : List Job} {st out : State} {e : Event} {es : List Event}

theorem distribute_sound (h : Instance s L a) (hk : Level K) (hj : s.used j)
    (sup : Supported K v (a j)) (d : Describes s K a b)
    (run : distribute K j v b jobs = some c) : Describes s K a c := by
  induction jobs generalizing b with
  | nil =>
    simp only [distribute,Option.some.injEq] at run
    exact run ▸ d
  | cons x xs ih =>
    rw [distribute] at run
    split at run
    · contradiction
    · rename_i ne
      obtain ⟨w,ok,rest⟩ := Option.bind_eq_some_iff.mp run
      exact ih (changeRow_sound d
        (fun hm _ hi => packet_sound hk hi sup (h.apart _ hm j hj ne)) ok) rest

theorem checkSource_sound (d : Describes s st.size a st.book)
    (ok : checkSource s st j v) : s.used j ∧ Supported st.size v (a j) := by
  simp only [checkSource,Bool.and_eq_true] at ok
  obtain ⟨⟨used,ord⟩,cert⟩ := ok
  obtain ⟨r,read,pose⟩ := d j used
  rw [read] at cert
  exact ⟨used,certify_sound ord cert pose⟩

theorem advance_sound (h : Instance s L a) (before : Represents s a st)
    (run : advance s st e = some out) : Represents s a out := by
  cases e with
  | update job =>
    rw [advance] at run
    obtain ⟨w,ok,rfl⟩ := Option.map_eq_some_iff.mp run
    exact ⟨before.1,changeRow_sound before.2 (fun hm _ hi _ _ _ => step_sound h hm hi) ok⟩
  | transfer j v jobs =>
    rw [advance] at run
    split at run
    · rename_i check
      obtain ⟨w,ok,rfl⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨hj,sup⟩ := checkSource_sound before.2 check
      exact ⟨before.1,distribute_sound h before.1 hj sup before.2 ok⟩
    · contradiction
  | double =>
    rw [advance] at run
    split at run
    · rename_i test
      cases run
      exact ⟨⟨Nat.mul_pos (by decide) before.1.1,test⟩,splitBook_sound before.2⟩
    · contradiction

theorem replay_sound (h : Instance s L a) (before : Represents s a st)
    (run : replay s st es = some out) : Represents s a out := by
  induction es generalizing st with
  | nil =>
    simp only [replay,Option.some.injEq] at run
    exact run ▸ before
  | cons x xs ih =>
    rw [replay] at run
    obtain ⟨w,ok,rest⟩ := Option.bind_eq_some_iff.mp run
    exact ih (advance_sound h before ok) rest

def vanished (s : Input) (b : Book) (m : Mark) : Bool :=
  s.used m && match b[m.val]? with
    | some r => r.all List.isEmpty
    | none => false

theorem vanished_false (d : Describes s K a b) (h : vanished s b j) : False := by
  rw [vanished,Bool.and_eq_true] at h
  obtain ⟨u,h⟩ := h
  obtain ⟨r,read,i,ps,_,hp,ok⟩ := d j u
  rw [read] at h
  exact ok.1 (List.isEmpty_iff.mp (List.all_eq_true.mp h ps (List.mem_of_getElem? hp)))

def runEmpty (s : Input) (K : Nat) (es : List Event) (j : Mark) : Bool :=
  0 < K && K ≤ 2048 &&
  match replay s (initialState K) es with
  | none => false
  | some st => vanished s st.book j

def Impossible (s : Input) := ∀ L a, Instance s L a → False

theorem runEmpty_sound (h : runEmpty s K es j) : Impossible s := by
  intro L a ok
  simp only [runEmpty,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,run⟩ := h
  split at run
  · contradiction
  · rename_i st r
    have init : Represents s a (initialState K) := ⟨hk,emptyBook_sound ok hk⟩
    exact vanished_false (replay_sound ok init r).2 run

theorem scene_to_instance {hs : Finset Mark} (small : L ≤ U) (sc : Scene L hs a)
    (occupies : ∀ m : Mark, s.used m → m ∉ hs) (paths : Satisfies a s.region) :
    Instance s L a := by
  exact ⟨small,fun i hi => sc.valid i (occupies i hi),
    fun i hi j hj => sc.disjoint i (occupies i hi) j (occupies j hj),paths⟩

theorem terminal_of_impossible {i : ClassId} (bad : Impossible s)
    (occ : ∀ m : Mark, s.used m → m ∉ holes i) : Terminal i s.region := by
  intro L p _ small h hc
  exact bad L p (scene_to_instance (small.trans window.2).le h occ hc)

theorem excluded_of_impossible {i : ClassId} {mask : Nat} (bad : Impossible ⟨mask,[]⟩)
    (occ : ∀ m : Mark, mask.testBit m → m ∉ holes i) : Excluded i := by
  intro L p _ small h
  exact bad L p (scene_to_instance (small.trans window.2).le h occ (by simp [Satisfies]))

end ConjectureLab.Pack18.Clip
