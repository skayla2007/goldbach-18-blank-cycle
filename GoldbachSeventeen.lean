import GoldbachMerge
/- 17-state single-mark checker.  The controller is exactly A..R minus E.
   No initial phase, special instruction, position test or extra symbol. -/
namespace GoldbachBounce.Seventeen
open State Clock
open IntegerTape (Machine Action rule embed)

abbrev Control := {s : State // s ≠ E}

def squash (s : State) : Control :=
  if h : s = E then ⟨M,by decide⟩ else ⟨s,h⟩

structure Command where
  write : Bool
  move : IntegerTape.Direction
  nextState : Control

def convert (a : Action) : Command := ⟨a.write,a.move,squash a.nextState⟩

def table (s : Control) (b : Bool) : Command :=
  convert ((rule s.val b).getD ⟨false,.left,A⟩)

structure World where
  state : Control
  head : Int
  cell : Int → Bool

def doStep (x : World) (a : Command) : World :=
  ⟨a.nextState, match a.move with | .left => x.head-1 | .right => x.head+1,
    fun i => if i = x.head then a.write else x.cell i⟩

def step (x : World) := doStep x (table x.state (x.cell x.head))

def run (x : World) : Nat → World
  | 0 => x
  | n+1 => step (run x n)

def seed : World := ⟨squash H, 0, fun i => decide (i = -7)⟩

theorem add (x : World) (n k : Nat) : run x (n+k) = run (run x n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,run,ih,run]

def compress (m : Machine) : World :=
  ⟨squash m.state,m.head-8,fun i => m.cell (i+8)⟩

theorem collapse (m : Machine) (a : Action) :
    compress (IntegerTape.perform m a) = doStep (compress m) (convert a) := by
  cases a with
  | mk w d s =>
    cases d <;> simp only [compress,IntegerTape.perform,IntegerTape.move,doStep,
      convert,World.mk.injEq,true_and]
    all_goals
      constructor
      · omega
      · funext i
        simp only [show i+8=m.head ↔ i=m.head-8 by omega]
        rfl

theorem after (m : Machine) (ok : Merge.Safe m) :
    ∃ m', IntegerTape.step m = some m' ∧ compress m' = step (compress m) := by
  unfold step IntegerTape.step
  have here : (compress m).cell (compress m).head = m.cell m.head := by
    change m.cell (m.head - 8 + 8) = _
    rw [Int.sub_add_cancel]
  rw [here]
  change (m.state = E → m.cell m.head = true) at ok
  change ∃ _, _ ∧ _ = doStep _ (table (squash m.state) _)
  cases hs : m.state <;> cases hb : m.cell m.head
  all_goals first | exact ⟨_,rfl,collapse _ _⟩ | exact absurd (ok hs) (by rw [hb]; decide)

-- A finite representation used only to certify the prefix.
def lift (h : Int) (c : Config) : World :=
  ⟨squash c.state,h,(embed h c).cell⟩

def track (c : Config) (h : Int) : Nat → Int × Config
  | 0 => (h,c)
  | n+1 =>
    let a := table (squash c.state) (c.right.headD false)
    let d : Action := ⟨a.write,a.move,a.nextState.val⟩
    track (IntegerTape.shift c d) (IntegerTape.move d h) n

theorem carry (h : Int) (c : Config) (a : Command) :
    let d : Action := ⟨a.write,a.move,a.nextState.val⟩
    doStep (lift h c) a = lift (IntegerTape.move d h) (IntegerTape.shift c d) := by
  rcases a with ⟨w,d,⟨s,ne⟩⟩
  let u : Action := ⟨w,d,s⟩
  have eq := congrArg Machine.cell (IntegerTape.perform_embed u c h)
  have same : squash s = ⟨s,ne⟩ := by simp [squash,ne]
  cases d <;> simp only [doStep,lift,IntegerTape.move,IntegerTape.shift,
    same,World.mk.injEq,true_and] <;> exact eq

theorem sim (c : Config) (h : Int) (n : Nat) :
    run (lift h c) n = lift (track c h n).1 (track c h n).2 := by
  induction n generalizing c h with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm,add,Nat.add_comm 1 n]
    have e : (lift h c).cell (lift h c).head = c.right.headD false := by
      change IntegerTape.symbol _ _ (h-h) = _
      rw [Int.sub_self]
      rfl
    change run (doStep (lift h c) (table (squash c.state) ((lift h c).cell (lift h c).head))) _ = _
    rw [e,carry,ih]
    rfl

def init : Config := ⟨H,zeros 6 [true],[]⟩

theorem initial : seed = lift 0 init := by
  change World.mk _ _ _ = World.mk _ _ _
  congr 1
  funext i
  change decide (i = -7) = IntegerTape.symbol _ _ (i-0)
  rw [Int.sub_zero]
  cases i with
  | ofNat n =>
    change decide ((n : Int) = -7) = IntegerTape.read [] n
    rw [IntegerTape.read_nil]
    simp only [decide_eq_false_iff_not]
    omega
  | negSucc n =>
    iterate 7 (cases n <;> first | rfl | rename_i n)
    change decide (Int.negSucc (n+7) = -7) = IntegerTape.read [] n
    rw [IntegerTape.read_nil]
    simp only [decide_eq_false_iff_not]
    omega

set_option maxRecDepth 4096 in
theorem boot : run seed 430 = compress (embed 0 (pair 8 2)) := by
  have eq : track init 0 430 = (-8,pair 8 2) := by decide +kernel
  rw [initial,sim,eq]
  change World.mk _ (-8) _ = World.mk _ (-8) _
  congr 1
  funext i
  change IntegerTape.symbol _ _ (i-(-8)) = IntegerTape.symbol _ _ (i+8-0)
  rw [show i-(-8)=i+8-0 by omega]

theorem synchronized (u : Nat) :
    ∃ m, IntegerTape.run IntegerTape.seed (558+u) = some m ∧
      run seed (430+u) = compress m := by
  induction u with
  | zero =>
    have a : checkpoint 5 = ⟨558,8,2⟩ := by decide +kernel
    have h := anchored 5
    rw [a] at h
    exact ⟨_,h,boot⟩
  | succ u ih =>
    obtain ⟨m,f,e⟩ := ih
    obtain ⟨d,h,k⟩ := after m (Merge.reachable _ _ f (by omega))
    refine ⟨d,?_,?_⟩
    · change IntegerTape.run _ ((558+u)+1) = _
      rw [IntegerTape.run_add,f]
      change IntegerTape.run m 1 = _
      rw [IntegerTape.run,h]
      rfl
    · rw [Nat.add_succ,run,e,k]

-- In particular merging cannot identify two different futures.
def expand (x : World) : Machine := ⟨x.state.val, x.head+8, fun i => x.cell (i-8)⟩

theorem recover (m : Machine) (h : Merge.Safe m) :
    IntegerTape.step (expand (compress m)) = IntegerTape.step m := by
  rcases m with ⟨s,p,f⟩
  change (s = E → f p = true) at h
  have e : expand (compress ⟨s,p,f⟩) = ⟨(squash s).val,p,f⟩ := by
    simp [expand,compress]
  rw [e]
  by_cases t : s = E
  · subst s
    have a := h rfl
    change ((rule M (f p)).map _) = ((rule E (f p)).map _)
    rw [a]
    rfl
  · simp [squash,t]

def Repeats := ∃ t p : Nat, 0 < p ∧ run seed t = run seed (t+p)
def TwoCycle := ∃ t : Nat, run seed t = run seed (t+2)
theorem sound (h : Repeats) : ¬ Goldbach := by
  obtain ⟨t,p,pos,eq⟩ := h
  have eq' := congrArg (fun v => run v 430) eq
  change run (run seed t) 430 = run (run seed (t+p)) 430 at eq'
  rw [← add,← add,Nat.add_comm t 430,Nat.add_comm (t+p) 430] at eq'
  obtain ⟨x,g,s⟩ := synchronized t
  obtain ⟨y,j,d⟩ := synchronized (t+p)
  rw [s,d] at eq'
  have z := recover x (Merge.reachable _ _ g (by omega))
  rw [eq',recover y (Merge.reachable _ _ j (by omega))] at z
  apply IntegerTape.repeats_iff.mp
  refine ⟨558+t+1,p,pos,?_⟩
  rw [show 558+t+1+p = 558+(t+p)+1 by omega,IntegerTape.run_add _ (558+t) 1,
    IntegerTape.run_add _ (558+(t+p)) 1,g,j]
  change (IntegerTape.step x).bind _ = (IntegerTape.step y).bind _
  rw [z]

theorem complete (bad : ¬ Goldbach) : TwoCycle := by
  obtain ⟨t,eq⟩ := IntegerTape.two_cycle_iff.mpr bad
  have eq' := congrArg (fun v => v.bind (fun m => IntegerTape.run m 558)) eq
  change (IntegerTape.run _ t).bind _ = (IntegerTape.run _ (t+2)).bind _ at eq'
  rw [← IntegerTape.run_add,← IntegerTape.run_add,
    Nat.add_comm t 558,Nat.add_comm (t+2) 558] at eq'
  obtain ⟨x,g,s⟩ := synchronized t
  obtain ⟨y,j,d⟩ := synchronized (t+2)
  rw [g,j] at eq'
  refine ⟨430+t,?_⟩
  rw [Nat.add_assoc,s,d,Option.some.inj eq']

theorem repeats_iff : Repeats ↔ ¬ Goldbach := by
  refine ⟨sound,fun bad => ?_⟩
  obtain ⟨t,e⟩ := complete bad
  exact ⟨t,2,by decide,e⟩

theorem two_cycle_iff : TwoCycle ↔ ¬ Goldbach := by
  refine ⟨?_,complete⟩
  rintro ⟨t,e⟩
  exact sound ⟨t,2,by decide,e⟩

theorem counterexample_iff : (∃ k, ¬ HasPair (2*k+4)) ↔ Repeats := by
  rw [repeats_iff,IntegerTape.counterexample_iff,IntegerTape.event_iff]

-- The same table from blank tape, for every possible initial state.
def blank (s : Control) : World := ⟨s,0,fun _ => false⟩

theorem blank_eq (s : Control) : blank s = lift 0 ⟨s.val,[],[]⟩ := by
  rcases s with ⟨s,h⟩
  simp [blank,lift,squash,h]
  funext i
  change false = IntegerTape.symbol [] [] (i-0)
  rw [Int.sub_zero]
  cases i <;> simp [IntegerTape.symbol]

def Outward (x : World) :=
  (x.state.val = G ∨ x.state.val = H ∨ x.state.val = P) ∧
  ∀ i, i ≤ x.head → x.cell i = false

theorem left (x : World) (d : Outward x) :
    Outward (step x) ∧ (step x).head = x.head-1 := by
  rcases x with ⟨⟨s,h⟩,p,f⟩
  obtain ⟨hs,hf⟩ := d
  change s = G ∨ s = H ∨ s = P at hs
  change ∀ i, i ≤ p → f i = false at hf
  unfold step
  change Outward (doStep _ (table _ (f p))) ∧ (doStep _ (table _ (f p))).head = _
  rw [hf p (by omega)]
  have a : ∀ i : Int, i ≤ p-1 → (if i=p then true else f i) = false := by
    intro i le
    rw [ite_eq_right (by omega)]
    exact hf _ (by omega)
  rcases hs with rfl | rfl | rfl
  · exact ⟨⟨.inl rfl,a⟩,rfl⟩
  · exact ⟨⟨.inr (.inl rfl),a⟩,rfl⟩
  · exact ⟨⟨.inr (.inr rfl),a⟩,rfl⟩

theorem drift (x : World) (d : Outward x) (k : Nat) :
    Outward (run x k) ∧ (run x k).head = x.head - k := by
  induction k with
  | zero => exact ⟨d,by simp [run]⟩
  | succ k ih =>
    rw [run]
    obtain ⟨a,b⟩ := left _ ih.1
    exact ⟨a,by rw [b,ih.2]; omega⟩

theorem launch (s : Control) (h : ¬ (s.val = A ∨ s.val = I)) :
    Outward (run (blank s) 12) := by
  rw [blank_eq,sim]
  generalize eq : track ⟨s.val,[],[]⟩ 0 12 = z
  have ok : (z.2.state = G ∨ z.2.state = H ∨ z.2.state = P) ∧
      z.2.left = [] ∧ z.2.right.headD false = false := by
    rw [← eq]
    rcases s with ⟨s,ne⟩
    change ¬(s = A ∨ s = I) at h
    dsimp only
    cases s <;> first | exact (h (.inl rfl)).elim | exact (h (.inr rfl)).elim | contradiction | decide +kernel
  rcases z with ⟨p,⟨s',l,r⟩⟩
  obtain ⟨st,ls,hd⟩ := ok
  change s' = G ∨ s' = H ∨ s' = P at st
  change l = [] at ls
  subst l
  constructor
  · rcases st with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · change ∀ i, i ≤ p → IntegerTape.symbol [] r (i-p) = false
    intro i le
    cases e : i-p with
    | ofNat n =>
      change i-p = (n : Int) at e
      have : n = 0 := by omega
      subst n
      exact hd
    | negSucc n => exact IntegerTape.read_nil n

theorem blank_classification (s : Control) :
    (∃ t p : Nat, 0 < p ∧ run (blank s) t = run (blank s) (t+p)) ↔
      s.val = A ∨ s.val = I := by
  constructor
  · rintro ⟨t,p,pos,loop⟩
    apply Classical.byContradiction
    intro no
    have f := congrArg (fun w => (run w 12).head) loop
    change (run (run _ t) 12).head = (run (run _ (t+p)) 12).head at f
    rw [← add,← add,Nat.add_comm t 12,Nat.add_comm (t+p) 12,add,add,
      (drift _ (launch s no) t).2,(drift _ (launch s no) (t+p)).2] at f
    omega
  · intro e
    refine ⟨13,2,by decide,?_⟩
    rw [blank_eq,sim,sim]
    have g : track ⟨s.val,[],[]⟩ 0 13 = track ⟨s.val,[],[]⟩ 0 (13+2) := by
      rcases e with a | a <;> rw [a] <;> decide +kernel
    rw [g]

#print axioms counterexample_iff
#print axioms two_cycle_iff
#print axioms blank_classification
end GoldbachBounce.Seventeen
