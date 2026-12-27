import GoldbachReadout
import GoldbachDensity

/- Separate M's two incoming edges. The added state S is encoded by none
   at the level of control states. An undefined instruction is a different
   none, at the level of the partial transition function. -/
namespace GoldbachBounce.Split
open State Clock
open IntegerTape (Direction Machine)

abbrev Control := Option State
def S : Control := none
def forget (s : Control) : State := s.getD M

structure Command where
  write : Bool
  dir : Direction
  target : Control

structure World where
  state : Control
  head : Int
  cell : Int → Bool

def erase (x : World) : Machine := ⟨forget x.state,x.head,x.cell⟩

def mark (s : State) (b : Bool) (a : IntegerTape.Action) : Command :=
  ⟨a.write,a.move,if s = B ∧ b = false then S else some a.nextState⟩

def full (s : Control) (b : Bool) : Command :=
  let a := (IntegerTape.rule (forget s) b).getD ⟨false,.left,A⟩
  mark (forget s) b a

def table (s : Control) (b : Bool) : Option Command :=
  if s = S ∧ b = true then none else some (full s b)

theorem edits : table (some B) false = some ⟨false,.left,S⟩ ∧
    table S false = some ⟨false,.left,some G⟩ ∧ table S true = none := by
  exact ⟨rfl,rfl,rfl⟩

def act (x : World) (a : Command) : World :=
  ⟨a.target,match a.dir with
            | .left => x.head - 1
            | .right => x.head + 1,
   fun i => if i=x.head then a.write else x.cell i⟩

def step (x : World) := (table x.state (x.cell x.head)).map (act x)
def run : Nat → Option World
  | 0 => some ⟨some R,0,fun _ => false⟩
  | n+1 => (run n).bind step

def Stop (x : World) := x.state = S ∧ x.cell x.head = true
def StopsAt (n : Nat) := ∃ x, run n = some x ∧ step x = none
def Halts := ∃ n, StopsAt n

-- This total trajectory is only a proof device.
def next (x : World) := act x (full x.state (x.cell x.head))
def path : Nat → World
  | 0 => ⟨some R,0,fun _ => false⟩
  | n+1 => next (path n)

theorem projection (x : World) :
    IntegerTape.step (erase x) = some (erase (next x)) := by
  rcases x with ⟨s,h,f⟩
  unfold IntegerTape.step next
  dsimp only [erase]
  cases s with
  | none => cases f h <;> rfl
  | some s => cases s <;> cases f h <;> rfl

theorem tracks (n : Nat) :
    IntegerTape.run IntegerTape.seed n = some (erase (path n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [IntegerTape.run_add,ih]
    change IntegerTape.run (erase (path n)) 1 = _
    rw [IntegerTape.run,projection]
    rfl

theorem clear (x : World) : step x = none ↔ Stop x := by
  unfold step table Stop
  split <;> simp_all

theorem live (n : Nat) (h : ∀ j < n, ¬ Stop (path j)) :
    run n = some (path n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih (fun j hj => h j (by omega))]
    change step (path n) = _
    have h₀ := h n (by omega)
    unfold Stop at h₀
    rw [step,table,ite_eq_right h₀]
    rfl

theorem agree (n : Nat) (x : World) (e : run n = some x) : path n = x := by
  induction n generalizing x with
  | zero => exact Option.some.inj e
  | succ n ih =>
    rw [run] at e
    cases hn : run n with
    | none => rw [hn] at e; contradiction
    | some y =>
      rw [hn] at e
      change step y = _ at e
      rw [step,table] at e
      rw [path,ih y hn]
      split at e
      · contradiction
      exact Option.some.inj e

def Hit (x : Machine) := x.state = B ∧ x.cell x.head = false ∧ x.cell (x.head-1) = true

theorem local_iff (x : World) : Stop (next x) ↔ Hit (erase x) := by
  rcases x with ⟨s,h,f⟩
  change Stop (act _ (full s (f h))) ↔ forget s = B ∧ f h = false ∧ f (h-1) = true
  have neq : h-1 ≠ h := by omega
  cases s with
  | none => cases e : f h <;> simp [Stop,act,full,mark,forget,S,IntegerTape.rule]
  | some s =>
    cases s <;> cases e : f h <;> simp [Stop,act,full,mark,forget,S,IntegerTape.rule,neq]

theorem only_if (h : Halts) : ¬ Goldbach := by
  obtain ⟨n,x,e,z⟩ := h
  have g := (clear x).mp z
  rw [← agree n x e] at g
  cases n with
  | zero => cases g.1
  | succ n => exact IntegerTape.event_iff.mp ⟨n,_,tracks n,(local_iff _).mp g⟩

theorem locked (m : Machine) (e : Hit m) (d : Nat) :
    ∃ y, IntegerTape.run m d = some y ∧ (y.state = B ∨ y.state = M) := by
  obtain ⟨s,b,l⟩ := e
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => exact ⟨m,rfl,.inl s⟩
    | 1 =>
      rw [IntegerTape.run,IntegerTape.step,s,b]
      exact ⟨_,rfl,.inr rfl⟩
    | n+2 =>
      rw [Nat.add_comm, IntegerTape.run_add,IntegerTape.localBounce m s b l]
      exact ih n (by omega)

theorem avoids (i j : Nat) (le : j ≤ (checkpoint i).time) : ¬ Hit (erase (path j)) := by
  intro e
  obtain ⟨y,v,z⟩ := locked _ e ((checkpoint i).time-j)
  have a := anchored i
  rw [← Nat.add_sub_of_le le,IntegerTape.run_add,tracks] at a
  cases Option.some.inj (v.symm.trans a)
  rcases z with z|z <;> cases z

theorem exact_stop (i : Nat) (a : (checkpoint i).p = 1) :
    StopsAt ((checkpoint i).time+3) ∧
    erase (path ((checkpoint i).time+3)) = sounding (checkpoint i).q := by
  let t := (checkpoint i).time
  have hit : erase (path (t+2)) = IntegerTape.embed 2 (trap (checkpoint i).q) :=
    Option.some.inj ((tracks _).symm.trans (anchored_signal _ a))
  have e : erase (path (t+1)) =
      IntegerTape.perform (IntegerTape.embed 0 (pair 1 (checkpoint i).q))
        ⟨true,.right,E⟩ := by
    apply Option.some.inj
    rw [← tracks,IntegerTape.run_add]
    have p := anchored i
    rw [a] at p
    rw [show t=(checkpoint i).time from rfl,p]
    rfl
  have earlier : ∀ j < t+3, ¬ Stop (path j) := by
    intro j h
    cases j with
    | zero => intro z; cases z.1
    | succ j =>
      rw [path,local_iff]
      by_cases le : j ≤ t
      · exact avoids i _ le
      rw [show j=t+1 by omega,e]
      intro z
      cases z.1
  refine ⟨⟨_,live (t+3) earlier,(clear _).mpr ?_⟩,?_⟩
  · change Stop (next (path (t+2)))
    rw [local_iff,hit]
    exact ⟨rfl,rfl,rfl⟩
  · apply Option.some.inj
    rw [← tracks,IntegerTape.run_add _ ((checkpoint i).time + 2) 1,anchored_signal _ a]
    exact move_once _

theorem halts_iff : Halts ↔ ¬ Goldbach := by
  refine ⟨only_if,?_⟩
  intro bad
  obtain ⟨j,h⟩ := IntegerTape.counterexample_iff.mpr (IntegerTape.event_iff.mpr bad)
  rcases stages j with ⟨ok,_⟩ | ⟨_,_,_,_,i,a,_⟩
  · exact (h (ok j (Nat.le_refl _))).elim
  exact ⟨_,(exact_stop i a).1⟩

theorem dead {t : Nat} (stop : StopsAt t) (n : Nat) : run (t+1+n) = none := by
  obtain ⟨x,e,z⟩ := stop
  induction n with
  | zero => rw [Nat.add_zero,run,e]; exact z
  | succ n ih => rw [← Nat.add_assoc,run,ih]; rfl

theorem unique {t u : Nat} (a : StopsAt t) (b : StopsAt u) : t = u := by
  have one {i j : Nat} (x : StopsAt i) (y : StopsAt j) : j ≤ i := by
    obtain ⟨v,g,_⟩ := y
    apply Nat.le_of_not_lt
    intro h
    rw [show j=i+1+(j-i-1) by omega,dead x] at g
    contradiction
  exact Nat.le_antisymm (one b a) (one a b)

def FirstBad (k : Nat) := (∀ j < k, HasPair (2*j+4)) ∧ ¬ HasPair (2*k+4)

def Output (n : Nat) (x : World) :=
  x.state = S ∧ x.head = 1 ∧
    ∀ i : Int, x.cell i = true ↔ (0 ≤ i ∧ i ≤ 1) ∨ (3 ≤ i ∧ i < n+3)

theorem output_shape (k : Nat) (x : World) (s : Stop x)
    (e : erase x = sounding (2*k+3)) : Output (2*k+4) x := by
  refine ⟨s.1,congrArg Machine.head e,?_⟩
  intro z
  change (erase x).cell z = true ↔ _
  rw [e]
  by_cases h : 3 ≤ z
  · obtain ⟨j,jh⟩ : ∃ j : Nat, z = j+3 := ⟨(z-3).toNat,by omega⟩
    rw [jh,sound_bit]
    omega
  by_cases neg : z < 0
  · obtain ⟨i,hz⟩ : ∃ i : Nat, z-1 = Int.negSucc (i+1) :=
      ⟨(-z-1).toNat,by omega⟩
    change IntegerTape.symbol [true,false,false] _ (z-1) = true ↔ _
    rw [hz]
    cases i with
    | zero => simp [IntegerTape.symbol,IntegerTape.read]; omega
    | succ i =>
      cases i <;> simp [IntegerTape.symbol,IntegerTape.read] <;> omega
  have p : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases p with p|p|p <;> subst z
  · exact ⟨fun _ => by omega,fun _ => rfl⟩
  · exact ⟨fun _ => by omega,fun _ => rfl⟩
  · exact ⟨fun g => (by cases g),fun _ => by omega⟩

theorem report (k : Nat) (b : FirstBad k) :
    ∃ t x, run t = some x ∧ step x = none ∧ Output (2*k+4) x ∧
      floorTime (k+1)+18 ≤ 6*t ∧ t ≤ deadline (2*k+4)+1 ∧ Scanned t (2*(k:Int)+7) := by
  obtain ⟨i,⟨a,c⟩,l,u⟩ := failure_signal k b.1 b.2
  obtain ⟨⟨x,v,z⟩,e⟩ := exact_stop i a
  rw [c,agree _ x v] at e
  obtain ⟨j,p,m,y,h⟩ := (footprint i (2*(k:Int)+7)).mpr (by omega)
  unfold clock at l
  exact ⟨_,_,v,z,output_shape _ x ((clear x).mp z) e,by omega,by omega,_,by omega,m,y,h⟩

theorem readout (t : Nat) (x : World) (p : run t = some x) (z : step x = none) :
    ∃ k, FirstBad k ∧ Output (2*k+4) x ∧ floorTime (k+1)+18 ≤ 6*t ∧
      t ≤ deadline (2*k+4)+1 ∧ Scanned t (2*(k:Int)+7) := by
  have stop : StopsAt t := ⟨x,p,z⟩
  have bad := only_if ⟨t,stop⟩
  obtain ⟨j,h⟩ := IntegerTape.counterexample_iff.mpr (IntegerTape.event_iff.mpr bad)
  rcases stages j with ⟨ok,_⟩ | ⟨k,_,f,g,_⟩
  · exact (h (ok _ (by omega))).elim
  obtain ⟨u,y,q,w,o⟩ := report k ⟨f,g⟩
  cases unique stop ⟨y,q,w⟩
  cases Option.some.inj (p.symm.trans q)
  exact ⟨_,⟨f,g⟩,o⟩

-- Counts defined transitions. A bound charging an extra transition for
-- the final halt instruction is also a valid (slightly weaker) bound.
def TimeBound (b : Nat) := ∀ t, StopsAt t → t ≤ b

theorem enough (b k : Nat) (bb : TimeBound b) (h : 6*b < floorTime (k+2)+18) :
    Goldbach ↔ CorrectThrough k := by
  refine ⟨fun ok i _ => ok i,?_⟩
  intro passed
  apply Classical.byContradiction
  intro no
  obtain ⟨t,x,p,z⟩ := halts_iff.mpr no
  obtain ⟨j,⟨_,r⟩,_,l,_⟩ := readout t x p z
  have e := bb t ⟨x,p,z⟩
  have a : k+2 ≤ j+1 := by
    have u : ¬ j ≤ k := fun lt => r (passed j lt)
    omega
  have lower : floorTime (k+2) ≤ floorTime (j+1) := by
    have := Nat.pow_le_pow_left a 4
    have := Nat.pow_le_pow_left a 3
    have := Nat.pow_le_pow_left a 2
    unfold floorTime
    omega
  omega

theorem enough_density (k b : Nat) (bb : TimeBound b) (lo : 9 ≤ k)
    (h : 12*b ≤ Density.penalty ((k-1)/2) * ((k-1)/2)^4) :
    Goldbach ↔ CorrectThrough k := by
  refine ⟨fun ok i _ => ok i,?_⟩
  intro passed
  apply Classical.byContradiction
  intro no
  obtain ⟨t,x,p,z⟩ := halts_iff.mpr no
  obtain ⟨j,⟨f,r⟩,_,_,_,_⟩ := readout t x p z
  have e := bb t ⟨x,p,z⟩
  have lt : k < j := Nat.lt_of_not_le (fun le => r (passed j le))
  obtain ⟨i,⟨a,c⟩,_⟩ := failure_signal j f r
  cases unique ⟨x,p,z⟩ (exact_stop i a).1
  obtain ⟨s,u,m,v,g⟩ := (footprint i (2*(k:Int)+8)).mpr (by omega)
  have w := Density.lower k s lo m v (by omega)
  omega

end GoldbachBounce.Split
