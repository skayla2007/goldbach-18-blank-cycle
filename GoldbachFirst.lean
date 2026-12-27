import GoldbachFrontier
/- First visits to the two new cells of a successful pair. -/
namespace GoldbachBounce.Clock
open State

def FirstAt (x : Int) (t : Nat) :=
  ¬Scanned t x ∧ ∃ m, IntegerTape.run IntegerTape.seed t = some m ∧ m.head = x

def ready (p q : Nat) : Config :=
  ⟨D,ones (q+1) (false::ones (p+1) [false,false]),[false]⟩

def reachedAt (t p q : Nat) := t + cost p 1 + cost q 1 + 2

theorem frontier_run (i p q : Nat)
    (a : (checkpoint i).p = p) (b : (checkpoint i).q = q)
    (hp : IsPrime p) (hq : IsPrime q) :
    Guarded.run start (reachedAt (checkpoint i).time p q - 1) = some (ready p q) ∧
    (checkpoint (i+1)).time =
      reachedAt (checkpoint i).time p q + (3*(p+q) + 16) := by
  have cp := (valid i).2.2.2
  rw [a,b] at cp
  have dp := (prime _ _ (correct p hp.1)).mp hp
  have dq := (prime _ _ (correct q hq.1)).mp hq
  have fp := correct p hp.1
  have fq := correct q hq.1
  rw [dp] at fp
  rw [dq] at fq
  have f := Guarded.check p 1 fp [false] (ones (q+1) [false]) (by decide)
  have g := Guarded.check q 1 fq (ones (p+1) [false,false]) [] (by simp [ones])
  rw [show p+2-1=p+1 by omega] at f
  rw [show q+2-1=q+1 by omega] at g
  constructor
  · unfold reachedAt
    exact Guarded.chain cp (Guarded.chain f (Guarded.chain (m:=1) (by rfl) g rfl) rfl)
      (by omega)
  · have lt : ¬p<2 := Nat.not_lt_of_le hp.1
    rw [checkpoint,jump,a,b]
    simp only [lt,ite_false,dp,dq,true_and,ite_true,ticks,reachedAt]
    omega

theorem previous {x : Config} {t : Nat}
    (g : Guarded.run start t = some x) (j : Int)
    (hi : Guarded.width x ≤ j+2) : ¬Scanned t j := by
  rintro ⟨u,lt,m,e,rfl⟩
  obtain ⟨y,h,_⟩ := Guarded.split g (Nat.le_of_lt lt)
  rw [start_eq,Guarded.physical h] at e
  cases Option.some.inj e
  have w := (Guarded.history g y.left.length).mpr (.inr ⟨u,lt,y,h,Nat.le_refl _⟩)
  change (Guarded.width x : Int) ≤ Guarded.pos y + 2 at hi
  unfold Guarded.pos at hi
  omega

theorem first_two (i p q : Nat)
    (a : (checkpoint i).p = p) (b : (checkpoint i).q = q)
    (hp : IsPrime p) (hq : IsPrime q) :
    FirstAt ((p : Int)+q+4) (reachedAt (checkpoint i).time p q) ∧
    FirstAt ((p : Int)+q+5) (reachedAt (checkpoint i).time p q + 1) := by
  obtain ⟨g,_⟩ := frontier_run i p q a b hp hq
  let x : Config := ⟨O,false::(ready p q).left,[]⟩
  let y : Config := ⟨J,false::x.left,[]⟩
  have u : Guarded.run start (reachedAt (checkpoint i).time p q) = some x :=
    Guarded.chain g (n:=1) (by rfl) (by unfold reachedAt; omega)
  have v : Guarded.run start (reachedAt (checkpoint i).time p q + 1) = some y :=
    Guarded.chain u (n:=1) (by rfl) rfl
  constructor
  · refine ⟨previous u _ ?_, IntegerTape.embed (Guarded.pos x) x,?_,?_⟩
    · simp [Guarded.width,x,ready,ones]
      omega
    · rw [start_eq,Guarded.physical u]
    · change Guarded.pos x = _
      simp [Guarded.pos,x,ready,ones]
      omega
  · refine ⟨previous v _ ?_, IntegerTape.embed (Guarded.pos y) y,?_,?_⟩
    · simp [Guarded.width,x,y,ready,ones]
      omega
    · rw [start_eq,Guarded.physical v]
    · change Guarded.pos y = _
      simp [Guarded.pos,x,y,ready,ones]
      omega

end GoldbachBounce.Clock
