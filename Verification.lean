import GoldbachBounce

/-! Restate the two directions using actual configurations at distinct
    times and quantification over all even numbers at least four. -/
namespace GoldbachBounce.IntegerTape

def SameConfiguration : Prop :=
  ∃ (i j : Nat) (m : Machine), i < j ∧ run seed i = some m ∧ run seed j = some m

theorem same_iff_repeats : SameConfiguration ↔ Repeats := by
  constructor
  · rintro ⟨i,j,m,lt,hi,hj⟩
    refine ⟨i,j-i,by omega,?_⟩
    rw [show i+(j-i) = j by omega,hi,hj]
  · rintro ⟨i,p,hp,eq⟩
    cases hi : run seed i with
    | none => exact (neverHalts ⟨i,hi⟩).elim
    | some m => exact ⟨i,i+p,m,by omega,hi,eq.symm.trans hi⟩

theorem counterexample_iff_same :
    (∃ n : Nat, 4 ≤ n ∧ n % 2 = 0 ∧ ¬ HasPair n) ↔ SameConfiguration := by
  rw [same_iff_repeats,repeats_iff,← event_iff,← counterexample_iff]
  constructor
  · rintro ⟨n,ge,even,bad⟩
    refine ⟨(n-4)/2,?_⟩
    rwa [show 2*((n-4)/2)+4 = n by omega]
  · rintro ⟨k,bad⟩
    exact ⟨2*k+4,by omega,by omega,bad⟩

theorem strong_goldbach_iff :
    (∀ n : Nat, 4 ≤ n → n % 2 = 0 → HasPair n) ↔ ¬ SameConfiguration := by
  rw [← counterexample_iff_same]
  constructor
  · rintro good ⟨n,ge,even,bad⟩
    exact bad (good n ge even)
  · intro no n ge even
    exact Classical.byContradiction fun bad => no ⟨n,ge,even,bad⟩

/-! Reading the number in the failure configuration. -/
def LeastFailure (n : Nat) : Prop :=
  4 ≤ n ∧ n % 2 = 0 ∧ ¬ HasPair n ∧
  ∀ j : Nat, 4 ≤ j → j % 2 = 0 → j < n → HasPair j

def Signal (m : Machine) : Prop :=
  m.state = .B ∧ m.cell m.head = false ∧ m.cell (m.head - 1) = true

-- Count the ones strictly to the right of the head, requiring zeros thereafter.
def Reports (n : Nat) : Prop :=
  ∃ t m, run seed t = some m ∧ Signal m ∧
    ∀ i : Nat, m.cell (m.head + (i : Int) + 1) = true ↔ i < n

theorem least_exists {n : Nat} (ge : 4 ≤ n) (even : n % 2 = 0) (bad : ¬ HasPair n) :
    ∃ j, LeastFailure j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j : Nat, 4 ≤ j ∧ j % 2 = 0 ∧ j < n ∧ ¬ HasPair j
    · obtain ⟨j,g,e,lt,no⟩ := earlier
      exact ih j lt g e no
    · refine ⟨n,ge,even,bad,?_⟩
      intro j g e lt
      exact Classical.byContradiction fun no => earlier ⟨j,g,e,lt,no⟩

theorem reach_before (k : Nat) (good : ∀ i, i < k → HasPair (2*i+4)) :
    Goes GoldbachBounce.seed (stage k) := by
  induction k with
  | zero => exact ⟨30,GoldbachBounce.boot⟩
  | succ k ih =>
    rcases stageStep k with ⟨_,go⟩ | ⟨no,_⟩
    · exact (ih fun i lt => good i (by omega)).trans go
    · exact (no (good k (by omega))).elim

theorem walk_failure (p q : Nat) (hp : 1 ≤ p) (hq : 2 ≤ q) (bad : ¬ HasPair (p+q)) :
    Goes (pair p q) (trap (p+q-1)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases last : p = 0
    · subst p
      rw [show 0+1+q-1=q by omega]
      exact ⟨2,boundary q⟩
    rcases testPair (p+1) q (by omega) hq with ⟨l,r,_⟩ | ⟨_,go⟩
    · exact (bad ⟨_,_,l,r,rfl⟩).elim
    · have next := ih (q+1) (by omega) (by omega)
        (by rw [show p+(q+1)=p+1+q by omega]; exact bad)
      rw [show p+(q+1)=p+1+q by omega] at next
      exact go.trans next

theorem count_cells (n i : Nat) : read (ones n [false]) i = true ↔ i < n := by
  induction n generalizing i with
  | zero =>
    cases i <;> simp [ones,read]
  | succ n ih =>
    rw [one]
    cases i with
    | zero => simp [read]
    | succ i => exact (ih i).trans (Nat.succ_lt_succ_iff.symm)

theorem reports_of_least {n : Nat} (h : LeastFailure n) : Reports n := by
  obtain ⟨ge,even,bad,good⟩ := h
  let k := (n-4)/2
  have eq : 2*k+2+2 = n := by unfold k; omega
  have start := reach_before k fun i lt => good _ (by omega) (by omega) (by omega)
  have finish := walk_failure (2*k+2) 2 (by omega) (by omega) (by rw [eq]; exact bad)
  rw [eq] at finish
  obtain ⟨t,h,path⟩ := transport (start.trans finish)
  refine ⟨t,_,path,⟨rfl,?_,?_⟩,?_⟩
  · change symbol _ _ (h-h) = false
    rw [Int.sub_self]
    rfl
  · change symbol _ _ (h-1-h) = true
    rw [show h-1-h = -1 by omega]
    rfl
  · intro i
    change symbol _ _ (h+(i : Int)+1-h) = true ↔ _
    rw [show h+(i : Int)+1-h = ((i+1 : Nat) : Int) by omega]
    change read (ones (n-1+1) [false]) i = true ↔ _
    rw [count_cells,show n-1+1=n by omega]

theorem return_to_B {m v : Machine} (start : Signal m) (finish : v.state = .B)
    (d : Nat) (path : run m d = some v) : m = v := by
  obtain ⟨st,here,left⟩ := start
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => exact Option.some.inj path
    | 1 =>
      rw [run,step,here,st] at path
      have eq : (perform m ⟨false,.left,.M⟩) = v := Option.some.inj path
      rw [← eq] at finish
      cases finish
    | d+2 =>
      rw [show d+2=2+d by omega,run_add,localBounce m st here left] at path
      exact ih d (by omega) path

theorem same_signal {i j : Nat} {m v : Machine}
    (hi : run seed i = some m) (hj : run seed j = some v)
    (si : Signal m) (sj : Signal v) : m = v := by
  rcases Nat.le_total i j with le | le
  · rw [show j=i+(j-i) by omega,run_add,hi] at hj
    exact return_to_B si sj.1 (j-i) hj
  · rw [show i=j+(i-j) by omega,run_add,hj] at hi
    exact (return_to_B sj si.1 (i-j) hi).symm

theorem reports_unique {n k : Nat} (rn : Reports n) (rk : Reports k) : n = k := by
  obtain ⟨i,m,hi,si,cn⟩ := rn
  obtain ⟨j,v,hj,sj,ck⟩ := rk
  rw [same_signal hi hj si sj] at cn
  have h1 := (cn n).symm.trans (ck n)
  have h2 := (cn k).symm.trans (ck k)
  omega

theorem reports_iff (n : Nat) : Reports n ↔ LeastFailure n := by
  refine ⟨?_,reports_of_least⟩
  intro rn
  have event : Event := by
    obtain ⟨t,m,path,signal,_⟩ := rn
    exact ⟨t,m,path,signal⟩
  obtain ⟨k,bad⟩ := counterexample_iff.mpr event
  obtain ⟨j,hj⟩ := least_exists (by omega) (by omega) bad
  rw [reports_unique rn (reports_of_least hj)]
  exact hj

theorem signal_reads_least {t : Nat} {m : Machine}
    (path : run seed t = some m) (signal : Signal m) :
    ∃ n, LeastFailure n ∧
      ∀ i : Nat, m.cell (m.head + (i : Int) + 1) = true ↔ i < n := by
  have e : Event := ⟨t,m,path,signal⟩
  obtain ⟨k,bad⟩ := counterexample_iff.mpr e
  obtain ⟨n,least⟩ := least_exists (by omega) (by omega) bad
  obtain ⟨j,v,hj,sj,cells⟩ := reports_of_least least
  refine ⟨n,least,?_⟩
  rw [same_signal path hj signal sj]
  exact cells

#print axioms signal_reads_least

#print axioms reports_iff
#print axioms GoldbachBounce.testPair
#print axioms GoldbachBounce.haltOnlyEdits
#print axioms boot
#print axioms neverHalts
#print axioms event_iff
#print axioms two_cycle_iff
#print axioms long_iff
#print axioms counterexample_iff_same
#print axioms strong_goldbach_iff

end GoldbachBounce.IntegerTape
