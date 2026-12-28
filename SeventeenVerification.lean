import GoldbachSeventeen
import Verification

/-! The one-mark controller has two physical coordinate systems in the proof.
The original head is eight cells to the right once the two runs synchronize. -/
namespace GoldbachBounce.Seventeen
open State Clock
open IntegerTape (Machine LeastFailure)

-- M at -7 is ambiguous because the original E also maps to M.
-- The preceding B0 at -6 still detects the failure cycle.
def Bell (x : World) : Prop :=
  x.state.val = B ∧ x.head = -6 ∧ x.cell (-6) = false

theorem b_flag {t : Nat} {m : Machine}
    (path : IntegerTape.run IntegerTape.seed t = some m)
    (st : m.state = B) (head : m.head = 2) (bit : m.cell 2 = false) : Flag m := by
  have next : IntegerTape.run IntegerTape.seed (t+1) =
      some (IntegerTape.perform m ⟨false,.left,M⟩) := by
    rw [IntegerTape.run_add,path]
    change IntegerTape.run m 1 = _
    rw [IntegerTape.run,IntegerTape.step,st,head,bit]
    rfl
  obtain ⟨_,_,_,eq⟩ := loud next ⟨rfl, by change m.head - 1 ≤ 1; omega⟩
  have l := congrArg (fun x : Machine => x.cell 1) eq
  change (if (1 : Int) = m.head then false else m.cell 1) = true at l
  rw [head] at l
  exact ⟨st,head,l,bit⟩

private theorem bell_flag {t : Nat} {m : Machine}
    (path : IntegerTape.run IntegerTape.seed t = some m) :
    Bell (compress m) ↔ Flag m := by
  have state : (squash m.state).val = B ↔ m.state = B := by
    cases m.state <;> decide +kernel
  change ((squash m.state).val = B ∧ m.head-8 = -6 ∧ m.cell 2 = false) ↔ _
  rw [state]
  exact ⟨fun ⟨s,h,b⟩ => b_flag path s (by omega) b,
         fun ⟨s,h,_,b⟩ => ⟨s,by omega,b⟩⟩

-- Compute the early prefix with a finite tape. Also count the 34
-- possible instruction keys, including the last new key C0 at time 418.
def keys (c : Config) (h : Int) : Nat → List (State × Int × Bool)
  | 0 => []
  | n+1 =>
    let b := c.right.headD false
    let a := table (squash c.state) b
    let d : IntegerTape.Action := ⟨a.write,a.move,a.nextState.val⟩
    ((squash c.state).val,h,b) :: keys (IntegerTape.shift c d) (IntegerTape.move d h) n

theorem key_mem (c : Config) (h : Int) (t n : Nat) (lt : t < n) :
    let x := run (lift h c) t
    (x.state.val,x.head,x.cell x.head) ∈ keys c h n := by
  induction n generalizing c h t with
  | zero => omega
  | succ n ih =>
    have e : (lift h c).cell (lift h c).head = c.right.headD false := by
      change IntegerTape.symbol _ _ (h-h) = _
      rw [Int.sub_self]
      rfl
    cases t with
    | zero =>
      simp only [run,keys,List.mem_cons,e]
      exact Or.inl rfl
    | succ t =>
      rw [Nat.add_comm t,add,show run (lift h c) 1 = step (lift h c) from rfl]
      unfold step
      rw [e,carry,keys]
      exact List.mem_cons_of_mem _ (ih _ _ t (by omega))

theorem key_realized (c : Config) (h : Int) (n : Nat) (s : State) (j : Int) (b : Bool)
    (mem : (s,j,b) ∈ keys c h n) :
    ∃ t < n, let x := run (lift h c) t
             x.state.val = s ∧ x.head = j ∧ x.cell x.head = b := by
  induction n generalizing c h with
  | zero => simp [keys] at mem
  | succ n ih =>
    have e : (lift h c).cell (lift h c).head = c.right.headD false := by
      change IntegerTape.symbol _ _ (h-h) = _
      rw [Int.sub_self]
      rfl
    rw [keys,List.mem_cons] at mem
    rcases mem with eq | tail
    · obtain ⟨rfl,rfl,rfl⟩ : s = (squash c.state).val ∧ j = h ∧ b = c.right.headD false := by
        simpa only [Prod.mk.injEq] using eq
      exact ⟨0,by omega,rfl,rfl,e⟩
    · obtain ⟨t,lt,r⟩ := ih _ _ tail
      refine ⟨1+t, by omega, ?_⟩
      rw [add,show run (lift h c) 1 = step (lift h c) from rfl]
      unfold step
      rw [e,carry]
      exact r

set_option maxRecDepth 8192 in
theorem coverage (s : Control) (b : Bool) :
    (s.val,b) ∈ (keys init 0 419).map (fun k => (k.1,k.2.2)) := by
  rcases s with ⟨s,h⟩
  change (s,b) ∈ (keys init 0 419).map (fun k => (k.1,k.2.2))
  cases s <;> first | contradiction | cases b <;> decide +kernel

set_option maxRecDepth 8192 in
theorem last_new : (C,false) ∉ (keys init 0 418).map (fun k => (k.1,k.2.2)) := by
  decide +kernel

theorem no_spare (s : Control) (b : Bool) :
    ∃ t < 419, (run seed t).state = s ∧ (run seed t).cell (run seed t).head = b := by
  obtain ⟨⟨state,j,bit⟩,mem,eq⟩ := List.mem_map.mp (coverage s b)
  change (state,bit) = (s.val,b) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨t,lt,a,_,r⟩ := key_realized _ _ _ _ _ _ mem
  rw [initial]
  exact ⟨t,lt,Subtype.ext a,r⟩

set_option maxRecDepth 8192 in
private theorem prefix_clear : (B,-6,false) ∉ keys init 0 430 := by decide +kernel

theorem bell_late {t : Nat} (h : Bell (run seed t)) : 430 ≤ t := by
  apply Nat.le_of_not_lt
  intro lt
  have m := key_mem init 0 t 430 lt
  rw [← initial] at m
  obtain ⟨s,a,b⟩ := h
  apply prefix_clear
  simpa only [s,a,b] using m

theorem m_example : (run seed 37).state.val = M ∧ (run seed 37).head = -7 ∧
    (run seed 39).state.val ≠ M := by
  rw [initial,sim,sim]
  decide +kernel

-- A false alarm is impossible, even during the first 430 transitions.
theorem bell_iff : (∃ t, Bell (run seed t)) ↔ ¬ Goldbach := by
  constructor
  · rintro ⟨t,f⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (bell_late f)
    obtain ⟨m,path,s⟩ := synchronized u
    rw [s] at f
    obtain ⟨st,h,l,r⟩ := (bell_flag path).mp f
    exact IntegerTape.event_iff.mp ⟨_,m,path,st,by rwa [h],by rwa [h]⟩
  intro bad
  obtain ⟨k,b⟩ := IntegerTape.counterexample_iff.mpr (IntegerTape.event_iff.mpr bad)
  rcases stages k with ⟨ok,_⟩ | ⟨_,_,_,_,i,a,_⟩
  · exact (b (ok _ (Nat.le_refl _))).elim
  let t := (checkpoint i).time+2
  have p := anchored_signal i a
  have q := keep p (trap_flag _) 279
  rw [show (checkpoint i).time+2+2*279 = 558+t by unfold t; omega] at q
  obtain ⟨m,y,s⟩ := synchronized t
  cases Option.some.inj (y.symm.trans q)
  exact ⟨430+t,by rw [s,bell_flag y]; exact trap_flag _⟩

theorem bell_returns {t : Nat} (h : Bell (run seed t)) :
    run seed (t+2) = run seed t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (bell_late h)
  obtain ⟨m,path,s⟩ := synchronized u
  rw [s,bell_flag path] at h
  have twice := keep path h 1
  obtain ⟨v,q,r⟩ := synchronized (u+2)
  rw [Nat.add_assoc 558] at twice
  cases Option.some.inj (q.symm.trans twice)
  rw [Nat.add_assoc 430,r,s]

-- The right block occupies cells -5 through n-6.
def Word (x : World) (n : Nat) := ∀ i : Nat, x.cell ((i : Int)-5) = true ↔ i < n

theorem bell_reads_least {t : Nat} (h : Bell (run seed t)) :
    ∃ n, LeastFailure n ∧ Word (run seed t) n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (bell_late h)
  obtain ⟨m,path,s⟩ := synchronized u
  rw [s] at h ⊢
  obtain ⟨st,z,l,r⟩ := (bell_flag path).mp h
  obtain ⟨n,bad,word⟩ := IntegerTape.signal_reads_least path ⟨st,by rwa [z],by rwa [z]⟩
  refine ⟨n,bad,fun i => ?_⟩
  change m.cell (i-5+8) = true ↔ i < n
  rw [show (i : Int)-5+8 = m.head+i+1 by omega]
  exact word i

theorem report_iff (n : Nat) :
    (∃ t, Bell (run seed t) ∧ Word (run seed t) n) ↔ LeastFailure n := by
  constructor
  · rintro ⟨t,h,w⟩
    obtain ⟨k,f,v⟩ := bell_reads_least h
    have h1 := (w k).symm.trans (v k)
    have h2 := (w n).symm.trans (v n)
    rwa [show n=k by omega]
  intro bad
  have no : ¬ Goldbach := by
    obtain ⟨lo,even,fail,_⟩ := bad
    intro good
    have e := good ((n-4)/2)
    rw [show 2*((n-4)/2)+4=n by omega] at e
    exact fail e
  obtain ⟨t,h⟩ := bell_iff.mpr no
  obtain ⟨m,f,v⟩ := bell_reads_least h
  have eq := IntegerTape.reports_unique (IntegerTape.reports_of_least f)
    (IntegerTape.reports_of_least bad)
  exact ⟨t,h,by rwa [← eq]⟩

-- At an even sample time the earlier deadline transfers with a shift
-- of 128 transitions. This checks an interval using two fixed tape bits.
theorem even_readout (k t : Nat) (late : 430 ≤ t) (even : t%2=0)
    (lo : deadline (2*k+4) ≤ t+128) :
    (Bell (run seed t) ∧ (run seed t).cell ((↑(2*k+4) : Int)-5) = false) ↔
      ¬ CorrectThrough k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le late
  obtain ⟨m,path,s⟩ := synchronized u
  rw [s,bell_flag path]
  change (Flag m ∧ m.cell ((↑(2*k+4) : Int)-5+8) = false) ↔ _
  rw [show (↑(2*k+4) : Int)-5+8 = ↑(2*k+4)+3 by omega]
  exact single_readout k (558+u) m (by omega) (by omega) path

def sample (n : Nat) : Nat := max 430 (deadline n - 128)

theorem through (n : Nat) (lo : 4 ≤ n) (even : n%2=0) :
    (Bell (run seed (sample n)) ∧ (run seed (sample n)).cell ((n : Int)-5) = false) ↔
      ∃ j : Nat, 4 ≤ j ∧ j%2=0 ∧ j ≤ n ∧ ¬ HasPair j := by
  let k := (n-4)/2
  have eq : 2*k+4=n := by unfold k; omega
  have time : 430 ≤ sample n := Nat.le_max_left _ _
  have par : sample n % 2 = 0 := by unfold sample deadline; omega
  have bound : deadline (2*k+4) ≤ sample n + 128 := by rw [eq]; unfold sample; omega
  have e := even_readout k (sample n) time par bound
  rw [eq] at e
  rw [e]
  constructor
  · intro no
    rcases stages k with ⟨good,_⟩ | ⟨j,h,_,bad,_⟩
    · exact (no good).elim
    exact ⟨2*j+4,by omega,by omega,by omega,bad⟩
  · rintro ⟨j,ge,ev,le,bad⟩ ok
    have h := ok ((j-4)/2) (by omega)
    rw [show 2*((j-4)/2)+4=j by omega] at h
    exact bad h

#print axioms no_spare
#print axioms coverage
#print axioms last_new
#print axioms through
#print axioms m_example
#print axioms bell_iff
#print axioms bell_returns
#print axioms report_iff
#print axioms even_readout
#print axioms Merge.first
#print axioms synchronized
#print axioms bell_late
end GoldbachBounce.Seventeen
