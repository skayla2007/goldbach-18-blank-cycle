import GoldbachRedirect
import GoldbachSplit
import Verification

/-! Cross-checks for the three named 18-state tables and the separate
19-state variant. None of the proofs import the Python enumeration. -/
namespace GoldbachBounce.Redirect
open IntegerTape (Machine)

-- Head coordinate and the whole tape agree at every time on the blank run.
theorem same_tape (v : Variant) (t : Nat) :
    ∃ a b, IntegerTape.run IntegerTape.seed t = some a ∧ run v t = some b ∧
      b.head = a.head ∧ b.cell = a.cell := by
  cases e : IntegerTape.run IntegerTape.seed t with
  | none => exact (IntegerTape.neverHalts ⟨t,e⟩).elim
  | some m => exact ⟨m,changeState v m,rfl,by rw [identical,e]; rfl,rfl,rfl⟩

def stateAt (v : Variant) (t : Nat) := (run v t).map Machine.state

-- Equalities of states are unchanged by an injective relabeling.
-- At times 10, 11, 24 the respective triples are PPC, CPC and PCC.
theorem samples (v : Variant) :
    (stateAt v 10, stateAt v 11, stateAt v 24) =
      match v with
      | .original => (some .P, some .P, some .C)
      | .viaJ => (some .C, some .P, some .C)
      | .viaP => (some .P, some .C, some .C) := by
  cases v <;> decide +kernel

theorem distinct (v w : Variant)
    (same : ∀ i j, (stateAt v i = stateAt v j ↔ stateAt w i = stateAt w j)) :
    v = w := by
  have a := same 10 11
  have b := same 10 24
  have x := samples v
  have y := samples w
  cases v <;> cases w <;> simp_all

#print axioms same_tape
#print axioms distinct
#print axioms reachable
#print axioms identical
end GoldbachBounce.Redirect

namespace GoldbachBounce.Split
open IntegerTape (LeastFailure)

theorem same_until_stop {t : Nat} {x : World} (e : run t = some x) :
    IntegerTape.run IntegerTape.seed t = some (erase x) := by
  rw [tracks,agree t x e]

theorem halt_iff_repeat : Halts ↔ IntegerTape.SameConfiguration := by
  rw [halts_iff,IntegerTape.same_iff_repeats,IntegerTape.repeats_iff]

theorem only_halt (s : Control) (b : Bool) :
    table s b = none ↔ s = S ∧ b = true := by
  unfold table
  split <;> simp_all

private theorem output_length {m n : Nat} {x : World} (a : Output m x) (b : Output n x) :
    m = n := by
  have ends {i j : Nat} (u : Output i x) (v : Output j x) : j ≤ i := by
    apply Nat.le_of_not_lt
    intro greater
    have e := (v.2.2 (i+3)).mpr (Or.inr ⟨by omega, by omega⟩)
    have := (u.2.2 (i+3)).mp e
    omega
  exact Nat.le_antisymm (ends b a) (ends a b)

theorem stops_with_iff (n : Nat) :
    (∃ t x, run t = some x ∧ step x = none ∧ Output n x) ↔ LeastFailure n := by
  constructor
  · rintro ⟨t,x,p,z,h⟩
    obtain ⟨k,⟨prior,bad⟩,word,_⟩ := readout t x p z
    have eq := output_length h word
    rw [eq]
    refine ⟨by omega,by omega,bad,?_⟩
    intro j ge even lt
    have e := prior ((j-4)/2) (by omega)
    rwa [show 2*((j-4)/2)+4 = j by omega] at e
  · rintro ⟨ge,even,bad,prior⟩
    let k := (n-4)/2
    have eq : 2*k+4=n := by unfold k; omega
    obtain ⟨t,x,p,z,h,_⟩ := report k ⟨fun j lt => prior _ (by omega) (by omega)
      (by omega),by rwa [eq]⟩
    rw [eq] at h
    exact ⟨t,x,p,z,h⟩

#print axioms only_halt
#print axioms same_until_stop
#print axioms halt_iff_repeat
#print axioms halts_iff
#print axioms exact_stop
#print axioms stops_with_iff
#print axioms enough
#print axioms enough_density
end GoldbachBounce.Split

/-! Kernel replay of one 18-state table with a first mismatch at move 313.
This is a witness, independent of the exhaustive Python classification. -/
namespace GoldbachBounce.Witness
open IntegerTape (Action rule shift)

-- Rows A through R, starting in A, in the same order as the Python output.
def alternative (s : State) (b : Bool) : Action :=
  match s with
  | .A => if b then ⟨true, .left, .A⟩ else ⟨true, .left, .B⟩
  | .B => if b then ⟨true, .left, .J⟩ else ⟨false, .right, .C⟩
  | .C => if b then ⟨true, .right, .D⟩ else ⟨false, .right, .H⟩
  | .D => if b then ⟨true, .right, .M⟩ else ⟨true, .right, .E⟩
  | .E => if b then ⟨true, .right, .H⟩ else ⟨false, .right, .F⟩
  | .F => if b then ⟨true, .right, .F⟩ else ⟨true, .right, .G⟩
  | .G => if b then ⟨true, .right, .Q⟩ else ⟨true, .right, .B⟩
  | .H => if b then ⟨false, .right, .K⟩ else ⟨false, .left, .I⟩
  | .I => if b then ⟨false, .left, .A⟩ else ⟨true, .left, .I⟩
  | .J => if b then ⟨true, .left, .J⟩ else ⟨false, .left, .B⟩
  | .K => if b then ⟨true, .right, .L⟩ else ⟨true, .right, .R⟩
  | .L => if b then ⟨true, .right, .L⟩ else ⟨true, .left, .I⟩
  | .M => if b then ⟨false, .right, .M⟩ else ⟨false, .left, .N⟩
  | .N => if b then ⟨true, .right, .M⟩ else ⟨false, .left, .O⟩
  | .O => if b then ⟨false, .left, .P⟩ else ⟨true, .left, .O⟩
  | .P => if b then ⟨true, .left, .E⟩ else ⟨true, .left, .P⟩
  | .Q => if b then ⟨false, .right, .Q⟩ else ⟨false, .right, .M⟩
  | .R => if b then ⟨false, .right, .R⟩ else ⟨true, .left, .N⟩

def observation (a : Action) : Bool × Bool :=
  (a.write, match a.move with | .left => false | .right => true)

-- Zero means no difference in the requested number of steps. Until a
-- difference occurs, both heads and the two tapes agree. Only the states
-- need to be stored separately. Count the first move as 1.
def firstDifference (x : Config) (s : State) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let b := x.right.headD false
    let a := alternative s b
    match rule x.state b with
    | none => offset + 1
    | some r =>
      if observation r = observation a then
        firstDifference (shift x r) a.nextState (offset+1) n
      else offset + 1

set_option maxRecDepth 8192 in
theorem diverges : firstDifference seed .A 0 313 = 313 := by decide +kernel
#print axioms diverges
end GoldbachBounce.Witness
