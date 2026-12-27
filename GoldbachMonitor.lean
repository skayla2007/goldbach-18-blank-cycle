import GoldbachBounce

/- Signals observable without inspecting the tape.
   "Left, right, left" recognizes the B phase of the trap on *any* tape.
   Seeing M twice, two ticks apart, recognizes the other phase. -/
namespace GoldbachBounce.IntegerTape
open GoldbachBounce.State
namespace Monitor

def get (s : State) (v : Bool) : Action :=
  (rule s v).getD ⟨false, .left, A⟩

theorem defined (s : State) (v : Bool) : rule s v = some (get s v) := by
  cases s <;> cases v <;> rfl

def inst (m : Machine) := get m.state (m.cell m.head)
def next (m : Machine) := perform m (inst m)
def right (a : Action) : Bool := match a.move with
  | .right => true
  | .left => false

theorem step_next (m : Machine) : step m = some (next m) := by
  rw [step, defined]; rfl

theorem run_next (m : Machine) (t : Nat) : run m (t+1) = run (next m) t := by
  rw [run, step_next]; rfl

theorem later {m : Machine} {t : Nat} (path : run seed t = some m) :
    run seed (t+1) = some (next m) := by
  rw [run_add,path]
  exact run_next m 0

theorem restore (m : Machine) (b : m.state = B) (v : m.cell m.head = false)
    (u : m.cell (m.head-1) = true) : next (next m) = m := by
  have h := localBounce m b v u
  rw [run_next,run_next] at h
  exact Option.some.inj h

def LRL (m : Machine) :=
  (next m).head = m.head-1 ∧ (next (next m)).head = m.head ∧
  (next (next (next m))).head = m.head-1

def MM (m : Machine) := m.state = M ∧ (next (next m)).state = M
def Bow (m : Machine) := m.state = B ∧ m.cell m.head = false ∧ m.cell (m.head-1) = true

theorem turns (s : State) (v u : Bool)
    (l : right (get s v) = false)
    (r : right (get (get s v).nextState u) = true)
    (l' : right (get (get (get s v).nextState u).nextState (get s v).write) = false) :
    s = B ∧ v = false ∧ u = true := by
  cases s <;> cases v <;> cases u <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩

theorem left (m : Machine) : (next m).head = m.head-1 ↔ right (inst m) = false := by
  change move (inst m) m.head = _ ↔ _
  unfold move right
  cases (inst m).move <;> simp <;> omega

theorem forwards (m : Machine) : (next m).head = m.head+1 ↔ right (inst m) = true := by
  change move (inst m) m.head = _ ↔ _
  unfold move right
  cases (inst m).move <;> simp <;> omega

theorem read_next (m : Machine) (h : (next m).head ≠ m.head) :
    (next m).cell (next m).head = m.cell (next m).head := by
  change (if (next m).head = m.head then (inst m).write else _) = _
  rw [ite_eq_right h]

theorem lrl_iff (m : Machine) : LRL m ↔ Bow m := by
  constructor
  · rintro ⟨h,k,z⟩
    have l := (left m).mp h
    have r := (forwards (next m)).mp (show _ = _ by omega)
    have q := (left (next (next m))).mp (show _ = _ by omega)
    have u := read_next m (by omega)
    rw [h] at u
    have v : (next (next m)).cell (next (next m)).head = (inst m).write := by
      rw [read_next _ (by omega), k]
      change (if m.head = m.head then (inst m).write else _) = _
      exact ite_eq_left rfl
    have eq : inst (next m) = get (inst m).nextState (m.cell (m.head-1)) := by
      rw [inst,h,u]; rfl
    rw [eq] at r
    have eq2 : inst (next (next m)) = get (inst (next m)).nextState (inst m).write := by
      rw [inst, v]; rfl
    rw [eq2,eq] at q
    exact turns m.state (m.cell m.head) (m.cell (m.head-1)) l r q
  · rintro ⟨b,v,u⟩
    have z := restore m b v u
    have h : (next m).head = m.head-1 := by
      rw [left, inst,b,v]; rfl
    exact ⟨h,congrArg Machine.head z, by rw [z,h]⟩

theorem mm_iff (m : Machine) : MM m ↔
    m.state = M ∧ m.cell m.head = true ∧ m.cell (m.head+1) = false := by
  unfold MM
  by_cases b : m.state = M
  · cases eq : m.cell m.head with
    | false =>
      have s : (next m).state = G := by
        change (inst m).nextState = G
        rw [inst,b,eq]; rfl
      have no : (next (next m)).state ≠ M := by
        change (inst (next m)).nextState ≠ M
        rw [inst,s]
        cases (next m).cell (next m).head <;> decide
      simp [no]
    | true =>
      have s : (next m).state = B := by
        change (inst m).nextState = B
        rw [inst,b,eq]; rfl
      have h : (next m).head = m.head+1 := by
        rw [forwards,inst,b,eq]; rfl
      have k := read_next m (by omega)
      rw [h] at k
      change _ ∧ (inst (next m)).nextState = M ↔ _
      rw [inst,s,h,k]
      cases m.cell (m.head+1) <;> simp [b,get,rule]
  · simp [b]

theorem mm_bow (m : Machine) (w : MM m) : Bow (next m) := by
  obtain ⟨b,v,u⟩ := (mm_iff m).mp w
  have h : (next m).head = m.head+1 := by
    rw [forwards,inst,b,v]; rfl
  refine ⟨?_,by rw [read_next _ (by omega),h,u],?_⟩
  · change (inst m).nextState = B
    rw [inst,b,v]; rfl
  · rw [h,show m.head+1-1 = m.head by omega]
    change (if m.head = m.head then (inst m).write else _) = true
    rw [ite_eq_left rfl,inst,b,v]; rfl

def Seen (test : Machine → Prop) := ∃ t m, run seed t = some m ∧ test m

theorem motion_iff : Seen LRL ↔ ¬ Goldbach := by
  simp only [Seen,lrl_iff,Bow]
  exact event_iff

theorem state_iff : Seen MM ↔ ¬ Goldbach := by
  rw [← event_iff]
  constructor
  · rintro ⟨t,m,g,h⟩
    exact ⟨t+1,next m,later g,mm_bow m h⟩
  · rintro ⟨t,m,g,b,v,u⟩
    have s : (next m).state = M := by
      change (inst m).nextState = M
      rw [inst,b,v]; rfl
    exact ⟨t+1,next m,later g,s,by rw [restore m b v u,s]⟩

-- A word of directions can be measured from successive head positions.
-- Here "true" means a step to the right.
def word (m : Machine) :=
  (right (inst m), right (inst (next m)), right (inst (next (next m))))

theorem word_iff (m : Machine) : word m = (false,true,false) ↔ LRL m := by
  simp only [word, Prod.mk.injEq, ← left, ← forwards, LRL]
  omega

def sample (c : Config) := right (get c.state (c.right.headD false))

def triple (n : Nat) : Option (Bool × Bool × Bool) := do
  let x ← GoldbachBounce.run GoldbachBounce.seed n
  let y ← GoldbachBounce.step x
  let z ← GoldbachBounce.step y
  return (sample x, sample y, sample z)

theorem paired (c : Config) (h : Int) :
    right (inst (embed h c)) = sample c := by
  have read : (embed h c).cell (embed h c).head = c.right.headD false := by
    change symbol c.left c.right (h-h) = _
    rw [Int.sub_self]
    rfl
  rw [inst,read]; rfl

theorem succ_embed {c d : Config} (h : Int)
    (g : GoldbachBounce.step c = some d) : ∃ j, next (embed h c) = embed j d := by
  rw [table_agrees,defined] at g
  change some (shift c _) = some d at g
  cases Option.some.inj g
  have read : (embed h c).cell (embed h c).head = c.right.headD false := by
    change symbol c.left c.right (h-h) = _
    rw [Int.sub_self]
    rfl
  rw [next,inst,read]
  exact ⟨_, perform_embed _ _ _⟩

theorem realize {n : Nat} {xs : Bool × Bool × Bool} (p : triple n = some xs) :
    ∃ m, run seed n = some m ∧ word m = xs := by
  unfold triple at p
  rw [← track_config _ 0] at p
  cases eq : track GoldbachBounce.seed 0 n with
  | none => rw [eq] at p; contradiction
  | some v =>
    rcases v with ⟨h,c⟩
    rw [eq] at p
    refine ⟨embed h c,by rw [seed_eq, run_embed, eq]; rfl,?_⟩
    change (GoldbachBounce.step c).bind _ = _ at p
    cases e : GoldbachBounce.step c with
    | none => rw [e] at p; contradiction
    | some d =>
      rw [e] at p
      change (GoldbachBounce.step d).bind _ = _ at p
      cases f : GoldbachBounce.step d with
      | none => rw [f] at p; contradiction
      | some z =>
        rw [f] at p
        obtain ⟨j,q⟩ := succ_embed h e
        obtain ⟨_,r⟩ := succ_embed j f
        rw [word,q,r,paired,paired,paired]
        exact Option.some.inj p

-- All other triples have already occurred by step 161.
def witness : Bool → Bool → Bool → Nat
  | false, false, false => 9
  | false, false, true => 16
  | false, true, _ => 0
  | true, false, false => 8
  | true, false, true => 158
  | true, true, false => 7
  | true, true, true => 1

set_option maxRecDepth 4096 in
theorem ordinary (a b c : Bool) (h : (a,b,c) ≠ (false,true,false)) :
    ∃ n m, n+3 ≤ 161 ∧ run seed n = some m ∧ word m = (a,b,c) := by
  have checked : witness a b c + 3 ≤ 161 ∧ triple (witness a b c) = some (a,b,c) := by
    cases a <;> cases b <;> cases c <;> first | contradiction | decide +kernel
  obtain ⟨m,g,k⟩ := realize checked.2
  exact ⟨_,m,checked.1,g,k⟩

theorem short (a b : Bool) : ∃ n m, n+2 ≤ 11 ∧ run seed n = some m ∧
    right (inst m) = a ∧ right (inst (next m)) = b := by
  have checked : witness a b b + 2 ≤ 11 ∧ triple (witness a b b) = some (a,b,b) := by
    cases a <;> cases b <;> decide +kernel
  obtain ⟨m,g,k⟩ := realize checked.2
  simp only [word, Prod.mk.injEq] at k
  exact ⟨_,m,checked.1,g,k.1,k.2.1⟩

theorem complete (a b c : Bool) :
    Seen (fun m => word m = (a,b,c)) ↔ (a,b,c) ≠ (false,true,false) ∨ ¬ Goldbach := by
  by_cases h : (a,b,c) = (false,true,false)
  · rw [h]
    simp only [Seen,word_iff,ne_eq,not_true_eq_false,false_or]
    exact motion_iff
  · obtain ⟨t,m,_,g,k⟩ := ordinary a b c h
    exact iff_of_true ⟨t,m,g,k⟩ (Or.inl h)

end Monitor
end GoldbachBounce.IntegerTape
