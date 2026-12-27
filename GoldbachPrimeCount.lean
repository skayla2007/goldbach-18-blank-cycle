import GoldbachBounce

/- An elementary counting estimate, using only Std. The purpose here is a
   time lower bound, independent of the truth of Goldbach's conjecture.
   No external results about the distribution of primes are assumed. -/

namespace GoldbachBounce.Density
open Classical
noncomputable section

-- Each prime is counted once. The range is 1 through n, inclusive.
def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + f (n+1)

def flag (n : Nat) : Nat := if IsPrime n then 1 else 0
def count (n : Nat) := tally flag n

def prod : Nat → Nat
  | 0 => 1
  | n+1 => prod n * (if IsPrime (n+1) then n+1 else 1)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

-- The entry at row m+n, column m of Pascal's triangle.
def pascal : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1, n+1 => pascal m (n+1) + pascal (m+1) n
termination_by m n => m+n

theorem pascal_high (m n : Nat) : pascal m n ≤ 2^(m+n) := by
  induction m generalizing n with
  | zero => rw [pascal]; exact Nat.pow_pos (by decide)
  | succ m ih =>
    induction n with
    | zero => rw [pascal]; exact Nat.pow_pos (by decide)
    | succ n jh =>
      have h := ih (n+1)
      rw [pascal, show m+1+(n+1)=m+1+n+1 by omega, Nat.pow_succ]
      rw [show m+(n+1) = m+1+n by omega] at h
      omega

theorem pascal_fact (m n : Nat) :
    pascal m n * (fact m * fact n) = fact (m+n) := by
  induction m generalizing n with
  | zero => simp [pascal, fact]
  | succ m ih =>
    induction n with
    | zero => simp [pascal, fact]
    | succ n jh =>
      have h := ih (n+1)
      rw [pascal, Nat.add_mul]
      have a : pascal m (n+1) * (fact (m+1) * fact (n+1)) =
          fact (m+1+n) * (m+1) := by
        rw [show m+1+n=m+(n+1) by omega, ← h,show fact (m+1)=fact m * (m+1) from rfl]
        grind
      have b : pascal (m+1) n * (fact (m+1) * fact (n+1)) =
          fact (m+1+n) * (n+1) := by
        rw [← jh, show fact (n+1)=fact n * (n+1) from rfl]
        grind
      rw [a,b,show m+1+(n+1)=m+1+n+1 by omega,show fact (m+1+n+1) = fact (m+1+n)*(m+1+n+1) from rfl]
      grind

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.lt_succ_self _
  | succ n ih => rw [fact]; exact Nat.mul_pos ih (Nat.succ_pos _)

theorem prod_pos (n : Nat) : 0 < prod n := by
  induction n with
  | zero => rw [prod]; decide
  | succ n ih =>
    rw [prod]
    apply Nat.mul_pos ih
    split <;> omega

theorem fact_dvd (p n : Nat) (pos : 0 < p) (le : p ≤ n) : p ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases e : p=n+1
    · rw [e]; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem coprime_lt {p a : Nat} (hp : IsPrime p) (ha : 0 < a) (lt : a < p) :
    p.Coprime a := by
  have h := Nat.gcd_pos_of_pos_left a (show 0<p from Nat.lt_of_lt_of_le (by decide) hp.1)
  have k := Nat.le_of_dvd ha (Nat.gcd_dvd_right p a)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_cases e : p.gcd a = 1
  · exact e
  exact (hp.2 (p.gcd a) (by omega) (by omega) (Nat.gcd_dvd_left p a)).elim

theorem coprime_fact {p n : Nat} (hp : IsPrime p) (lt : n < p) :
    p.Coprime (fact n) := by
  induction n with
  | zero => rw [fact]; exact Nat.coprime_one_right _
  | succ n ih =>
    rw [fact]
    exact (ih (by omega)).mul_right (coprime_lt hp (by omega) lt)

theorem coprime_prod {p n : Nat} (hp : IsPrime p) (lt : n < p) :
    p.Coprime (prod n) := by
  induction n with
  | zero => rw [prod]; exact Nat.coprime_one_right _
  | succ n ih =>
    rw [prod]
    apply (ih (by omega)).mul_right
    split
    · exact coprime_lt hp (by omega) lt
    exact Nat.coprime_one_right _

theorem central {p n : Nat} (hp : IsPrime p) (lt : n < p) (le : p ≤ n+n) :
    p ∣ pascal n n := by
  have h := fact_dvd p _ (by omega) le
  rw [← pascal_fact] at h
  have c := coprime_fact hp lt
  exact (c.mul_right c).dvd_of_dvd_mul_right h

theorem prod_dvd (n m : Nat) (lo : n ≤ m) (hi : m ≤ n+n) :
    prod m ∣ prod n * pascal n n := by
  induction lo with
  | refl => exact Nat.dvd_mul_right _ _
  | @step m le ih =>
    have hl : n ≤ m := le
    obtain ⟨a,ha⟩ := ih (by omega)
    rw [prod]
    split
    · rename_i hp
      have h := Nat.dvd_mul_left_of_dvd (central hp (by omega : n<m+1) hi) (prod n)
      rw [ha] at h
      obtain ⟨b,hb⟩ := (coprime_prod hp (by omega : m<m+1)).dvd_of_dvd_mul_left h
      exact ⟨b, by rw [ha,hb,Nat.mul_assoc]⟩
    exact ⟨a, by rw [ha,Nat.mul_one]⟩

theorem prod_le {m n : Nat} (le : m ≤ n) : prod m ≤ prod n := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    rw [prod]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by split <;> omega))

theorem doubling (n : Nat) : prod (n+n) ≤ prod n * 2^(n+n) := by
  have pos : 0 < pascal n n := by
    have e := fact_pos (n+n)
    rw [← pascal_fact] at e
    exact (Nat.pos_of_mul_pos_right e)
  exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (prod_pos n) pos)
    (prod_dvd n (n+n) (by omega) (Nat.le_refl _))) (Nat.mul_le_mul_left _ (pascal_high n n))

theorem prod_dyadic (k : Nat) : prod (2^k) ≤ 2^(2*2^k) := by
  induction k with
  | zero =>
    have hn : ¬ IsPrime 1 := fun h => by have := h.1; omega
    simp [prod,hn]
  | succ k ih =>
    rw [show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ]; omega]
    apply Nat.le_trans (doubling _)
    apply Nat.le_trans (Nat.mul_le_mul_right _ ih)
    rw [← Nat.pow_add,show 2*2^k + (2^k+2^k)=2*(2^k+2^k) by omega]
    exact Nat.le_refl _

theorem prod_upper (n : Nat) : prod n ≤ 2^(4*n) := by
  by_cases h : n=0
  · subst n; simp [prod]
  have e := Nat.log2_self_le h
  apply Nat.le_trans (prod_le (Nat.le_of_lt Nat.lt_log2_self))
  apply Nat.le_trans (prod_dyadic _)
  rw [Nat.pow_le_pow_iff_right (by decide : 1<2),Nat.pow_succ]
  omega

theorem count_le (n : Nat) : count n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold count at *
    rw [tally,flag]
    split <;> omega

theorem prod_lower (e n : Nat) :
    2^(e * count n) ≤ 2^(e * 2^e) * prod n := by
  induction n with
  | zero =>
    change 2^(e*0) ≤ _
    rw [Nat.mul_zero,Nat.pow_zero,prod,Nat.mul_one]
    exact Nat.pow_pos (by decide)
  | succ n ih =>
    by_cases h : n+1 ≤ 2^e
    · have h' := Nat.mul_le_mul_left e (Nat.le_trans (count_le _) h)
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h')
        (Nat.le_mul_of_pos_right _ (prod_pos _))
    unfold count at *
    rw [tally,flag,prod]
    by_cases p : IsPrime (n+1)
    · rw [ite_eq_left p,ite_eq_left p,Nat.mul_add,Nat.mul_one,Nat.pow_add,← Nat.mul_assoc]
      exact Nat.mul_le_mul ih (by omega)
    rw [ite_eq_right p,ite_eq_right p,Nat.add_zero,Nat.mul_one]
    exact ih

theorem count_bound {n e : Nat} (h : 2^(2*e) ≤ n) : e * count n ≤ 5*n := by
  have u := Nat.le_trans (prod_lower e n) (Nat.mul_le_mul_left _ (prod_upper n))
  rw [← Nat.pow_add,Nat.pow_le_pow_iff_right (by decide : 1<2)] at u
  rw [show 2*e=e+e by omega,Nat.pow_add] at h
  have e' := Nat.mul_le_mul_right (2^e) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=e)))
  omega

end
end GoldbachBounce.Density
