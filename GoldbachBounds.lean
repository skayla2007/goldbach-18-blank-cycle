import GoldbachFirst
/- Effective bounds for the ordinary blank, binary, 18-state cycle machine.
   No estimate for the distribution of primes is assumed. -/
namespace GoldbachBounce.Clock

theorem half_factor (m : Nat) (lo : 1 ≤ m) : factor (2*m) = m := by
  obtain ⟨a,b,c,d⟩ := correct (2*m) (by omega)
  have v := Nat.le_of_dvd (show 0 < 2*m - factor (2*m) by omega)
    (Nat.dvd_sub c (Nat.dvd_refl _))
  have w : ¬ factor (2*m) < m := fun e => d m e (by omega) (Nat.dvd_mul_left m 2)
  omega

theorem even_series (m : Nat) (lo : 1 ≤ m) :
    3 * series (2*m) m m = 4*m*(m+1)*(m+2) := by
  have e := grouped (2*m) (m-1) 1 m (by omega) (by
    intro i a b
    apply Nat.div_eq_of_lt_le (k:=1) <;> omega)
  rw [show m-1+1=m by omega] at e
  unfold first second at e
  have pos : m-1+1=m := by omega
  generalize m-1 = z at *
  grind

theorem even_ticks (m q : Nat) (lo : 2 ≤ m) :
    3 * ticks (2*m) q (factor (2*m)) (factor q) =
      4*m*(m+1)*(m+2) + 18*m + 36 := by
  have s := even_series m (by omega)
  have no : m ≠ 1 := by omega
  rw [half_factor m (by omega)]
  simp only [ticks,no,ite_false,cost,show 2*m-m = m by omega]
  omega

theorem fee_high (n d : Nat) (lo : 1 ≤ d) (hi : d < n) :
    fee n d + d*d + 8*d ≤ n*n + 8*n := by
  let h := (n-1)/d
  have hz : 1 ≤ h := by
    unfold h
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have cap := Nat.div_mul_le_self (n-1) d
  have z : h*d + 1 ≤ n := by unfold h; omega
  have small : h+d ≤ n := by
    have tail := Nat.mul_le_mul_left (h-1) lo
    have split : h*d = d + (h-1)*d := by
      have u : h-1+1=h := by omega
      generalize h-1 = r at *
      grind
    omega
  have f := expanded n d h lo hi rfl
  have a : d*d ≤ h*(d*d) := by simpa using Nat.mul_le_mul_right (d*d) hz
  obtain ⟨r,v⟩ : ∃ r, n=h*d+r := ⟨n-h*d,by omega⟩
  have t : 2*n*h*d + d*d ≤ n*n + h*(h+1)*(d*d) := by
    rw [v]
    grind
  omega


theorem series_le (n d k : Nat) (lo : 1 ≤ d) (hi : d+k ≤ n) :
    6*series n d k + second (d+k-1) + 24*first (d+k-1) ≤
      6*k*(n*n+8*n) + second (d-1) + 24*first (d-1) := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    have a := fee_high n (d+k) (by omega) (by omega)
    have b := ih (by omega)
    have e : second (d+k) = second (d+k-1) + 6*((d+k)*(d+k)) := by
      simpa only [show d+k-1+1=d+k by omega] using second_step (d+k-1)
    have u : first (d+k) = first (d+k-1) + 2*(d+k) := by
      simpa only [show d+k-1+1=d+k by omega] using first_step (d+k-1)
    rw [series,show d+(k+1)-1=d+k by omega,e,u]
    rw [Nat.mul_add 6 k, Nat.add_mul (6*k)]
    omega

theorem include_series (n b i m : Nat) :
    series n (b+i) m ≤ series n b (i+m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [series,← Nat.add_assoc i m,series, Nat.add_assoc b]
    exact Nat.add_le_add_left ih _

theorem cost_high (n d : Nat) (lo : 1 ≤ d) (hi : d < n) :
    6*cost n d + 19*n ≤ 4*n^3 + 21*n^2 + 6 := by
  have a := include_series n 1 (d-1) (n-d)
  rw [show 1+(d-1)=d by omega,show d-1+(n-d)=n-1 by omega] at a
  have b := series_le n 1 (n-1) (by omega) (by omega)
  rw [show 1+(n-1)=n by omega] at b
  unfold second first at b
  unfold cost
  have e : n-1+1=n := by omega
  generalize n-1 = z at *
  have h : n+2-d ≤ n+1 := by omega
  subst n
  have B : 6*z*((z+1)*(z+1)+8*(z+1)) + 6*(z+1+1) + 19*(z+1) =
      4*(z+1)^3 + 21*(z+1)^2 + 6 + z*(z+1)*(2*z+1) + 24*(z*(z+1)) := by grind
  omega

/- All budgets through the stage estimates use six times the number
   of transitions. This keeps the arithmetic in the natural numbers. -/
def weight (n : Nat) := 4*n^3 + 21*n^2 + 60
def bill (p q : Nat) := 6 * ticks p q (factor p) (factor q)

theorem bill_le (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    bill p q ≤ weight p + weight q := by
  have a := cost_high p _ (correct p hp).1 (correct p hp).2.1
  have b := cost_high q _ (correct q hq).1 (correct q hq).2.1
  have t : ticks p q (factor p) (factor q) ≤
      cost p (factor p) + cost q (factor q) + 3*(p+q)+18 := by
    unfold ticks
    split <;> first | omega | split <;> omega
  unfold bill weight
  omega

def ev (m : Nat) := 8*m^3 + 24*m^2 + 52*m + 72
theorem bill_even (m q : Nat) (lo : 2 ≤ m) : bill (2*m) q = ev m := by
  have t := even_ticks m q lo
  have e : ev m = 2*(4*m*(m+1)*(m+2)+18*m+36) := by unfold ev; grind
  unfold bill
  omega

-- The first k odd charges from 3 onward, and first k even charges from 4.
def oddSum (k : Nat) := 8*k^4+60*k^3+128*k^2+161*k
def evenSum (k : Nat) := 2*k^4+20*k^3+88*k^2+226*k

theorem odd_step (k : Nat) : oddSum (k+1) = oddSum k + weight (2*k+3) := by
  unfold oddSum weight
  grind

theorem even_step (k : Nat) : evenSum (k+1) = evenSum k + ev (k+2) := by
  unfold evenSum ev
  grind

def odds (p : Nat) := oddSum ((p-1)/2)
def evens (p : Nat) := evenSum ((p-2)/2)
def budget (p : Nat) := odds p + evens p

theorem next_odd (p : Nat) (hp : 3 ≤ p) (odd : p%2=1) :
    odds p = odds (p-1) + weight p ∧ evens p = evens (p-1) := by
  have v := odd_step ((p-1-1)/2)
  rw [show (p-1-1)/2+1=(p-1)/2 by omega, show 2*((p-1-1)/2)+3=p by omega] at v
  exact ⟨v, by unfold evens; rw [show (p-2)/2=(p-1-2)/2 by omega]⟩

theorem next_even (p : Nat) (hp : 4 ≤ p) (even : p%2=0) :
    odds p = odds (p-1) ∧ evens p = evens (p-1) + ev (p/2) := by
  have v := even_step ((p-1-2)/2)
  rw [show (p-1-2)/2+1=(p-2)/2 by omega, show (p-1-2)/2+2=p/2 by omega] at v
  exact ⟨by unfold odds; rw [show (p-1)/2=(p-1-1)/2 by omega],v⟩

theorem odds_mono {p q : Nat} (le : p ≤ q) : odds p ≤ odds q := by
  unfold odds
  have h : (p-1)/2 ≤ (q-1)/2 := by omega
  generalize (p-1)/2 = x, (q-1)/2 = y at *
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [odd_step]; omega

theorem odds_low (p : Nat) (hp : 2 ≤ p) : odds p ≤ odds (p-1) + weight p := by
  by_cases h : p=2
  · subst p; decide
  by_cases even : p%2=0
  · rw [(next_even _ (by omega) even).1]; omega
  exact Nat.le_of_eq (next_odd _ (by omega) (by omega)).1

theorem charge (p q : Nat) (hp : 3 ≤ p) (hq : 2 ≤ q) (even : (p+q)%2=0) :
    bill p q + budget (p-1) + odds (q-1) ≤ budget p + odds q := by
  unfold budget
  by_cases h : p%2=0
  · obtain ⟨a,b⟩ := next_even p (by omega) h
    have t := bill_even (p/2) q (by omega)
    rw [show 2*(p/2)=p by omega] at t
    have u := odds_mono (show q-1≤q by omega)
    omega
  obtain ⟨a,b⟩ := next_odd p hp (by omega)
  have f := (next_odd q (by omega) (by omega)).1
  have t := bill_le p q (by omega) hq
  omega


theorem weight_mono {p q : Nat} (h : p ≤ q) : weight p ≤ weight q := by
  unfold weight
  have a := Nat.pow_le_pow_left h 3
  have b := Nat.pow_le_pow_left h 2
  omega

def Here (i p q : Nat) := (checkpoint i).p = p ∧ (checkpoint i).q = q
def clock (i : Nat) := 6*(checkpoint i).time

theorem next_bill (i p q : Nat) (here : Here i p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    clock (i+1) = clock i + bill p q ∧
    ((IsPrime p ∧ IsPrime q ∧ Here (i+1) (p+q) 2) ∨
     (¬(IsPrime p ∧ IsPrime q) ∧ Here (i+1) (p-1) (q+1))) := by
  obtain ⟨a,b⟩ := here
  have f := prime p _ (correct p hp)
  have g := prime q _ (correct q hq)
  have lt : ¬p<2 := by omega
  unfold clock bill Here
  rw [checkpoint,jump,a,b]
  simp only [lt,ite_false]
  split <;> rename_i h
  · exact ⟨Nat.mul_add _ _ _,.inl ⟨f.mpr h.1,g.mpr h.2,rfl,rfl⟩⟩
  exact ⟨Nat.mul_add _ _ _,.inr ⟨fun v => h ⟨f.mp v.1,g.mp v.2⟩,rfl,rfl⟩⟩

-- Over a successful search interval the first prime pair occurs with
-- q ≤ p. Odd right costs are covered by unused odd left costs, except
-- possibly at the midpoint. The small exception is 4 = 2+2.
theorem success_bound (i p q k : Nat) (here : Here i p q) (hq : 2 ≤ q)
    (size : p+q = 2*k+4) (good : ∃ a b, IsPrime a ∧ IsPrime b ∧
      a+b = 2*k+4 ∧ b ≤ a ∧ a ≤ p) :
    ∃ j, Here j (2*k+4) 2 ∧ clock i + bill p q ≤ clock j ∧
      clock j + odds (q-1) ≤ clock i + budget p + weight (k+2) + 136 := by
  induction p using Nat.strongRecOn generalizing i q with
  | ind p ih =>
    obtain ⟨a,b,pa,pb,ab,ba,ap⟩ := good
    have hp := pa.1
    obtain ⟨t,v|v⟩ := next_bill i p q here (by omega) hq
    · refine ⟨i+1,size ▸ v.2.2,by omega,?_⟩
      by_cases small : p=2
      · have e : q=2 := by omega
        have f : k=0 := by omega
        subst p q k
        have y : bill 2 2 = 312 := by decide +kernel
        rw [t,y,show budget 2 = 0 by decide,show odds (2-1)=0 by decide,show weight (0+2) = 176 by decide]
        omega
      have h := charge p q (by omega) hq (by omega)
      have u : odds q ≤ budget (p-1) + weight (k+2) := by
        have l := odds_mono (show q-1 ≤ p-1 by omega)
        have r := odds_low q hq
        have w := weight_mono (show q ≤ k+2 by omega)
        unfold budget
        omega
      omega
    have lt : a < p := by
      by_cases same : a=p
      · have e : b=q := by omega
        exact (v.1 ⟨same ▸ pa,e ▸ pb⟩).elim
      omega
    obtain ⟨j,atj,lo,hi⟩ := ih (p-1) (by omega) (i+1) (q+1) v.2 (by omega) (by omega)
      ⟨a,b,pa,pb,ab,ba,by omega⟩
    rw [Nat.add_sub_cancel] at hi
    have h := charge p q (by omega) hq (by omega)
    exact ⟨j,atj,by omega,by omega⟩

-- If the stage fails, both halves are charged, with one last p=2 trial.
theorem failure_bound (i p q k : Nat) (here : Here i p q) (hq : 2 ≤ q)
    (hp : 2 ≤ p) (size : p+q=2*k+4) (bad : ¬ HasPair (2*k+4)) :
    ∃ j, Here j 1 (2*k+3) ∧ clock i + bill p q ≤ clock j ∧
      clock j + odds (q-1) ≤ clock i + budget p + odds (2*k+1) + weight 2 + weight (2*k+2) := by
  induction p using Nat.strongRecOn generalizing i q with
  | ind p ih =>
    obtain ⟨t,v|v⟩ := next_bill i p q here hp hq
    · exact (bad ⟨p,q,v.1,v.2.1,size⟩).elim
    by_cases last : p=2
    · subst p
      have e : q=2*k+2 := by omega
      have r := bill_le 2 q (by decide) hq
      rw [e] at r
      refine ⟨i+1,?_,by omega,?_⟩
      · rw [show 2*k+3=q+1 by omega]
        exact v.2
      rw [e,show 2*k+2-1 = 2*k+1 by omega]
      rw [e] at t
      omega
    obtain ⟨j,atj,lo,hi⟩ := ih (p-1) (by omega) (i+1) (q+1) v.2 (by omega)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hi
    have h := charge p q (by omega) hq (by omega)
    exact ⟨j,atj,by omega,by omega⟩


def successCharge (k : Nat) := 10*k^4+84*k^3+261*k^2+519*k+312
def failureCharge (k : Nat) := 18*k^4+172*k^3+524*k^2+812*k+352

theorem budget_start (k : Nat) : budget (2*k+2) = oddSum k + evenSum k := by
  unfold budget odds evens
  rw [show (2*k+2-1)/2=k by omega,show (2*k+2-2)/2=k by omega]

theorem success_formula (k : Nat) :
    successCharge k = budget (2*k+2) + weight (k+2) + 136 := by
  rw [budget_start]
  unfold successCharge oddSum evenSum weight
  grind

theorem failure_formula (k : Nat) :
    failureCharge k =
      budget (2*k+2) + odds (2*k+1) + weight 2 + weight (2*k+2) := by
  rw [budget_start]
  unfold odds
  rw [show (2*k+1-1)/2=k by omega]
  unfold failureCharge oddSum evenSum weight
  grind

-- Ninety times the upper time budget at the start of stage k.
def cap (k : Nat) := 30*k^5+240*k^4+725*k^3+2250*k^2+1435*k+2700
theorem cap_step (k : Nat) : cap (k+1) = cap k + 15*successCharge k := by
  unfold cap successCharge
  grind

theorem start_charge (k : Nat) : ev (k+1) ≤ bill (2*k+2) 2 := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    rw [show 2*(k+1)+2=2*(k+1+1) by omega,bill_even _ _ (by omega)]
    exact Nat.le_refl _

def floorTime (k : Nat) := 180 + 2*k^4 + 12*k^3 + 40*k^2 + 102*k
theorem floor_step (k : Nat) :
    floorTime (k+1) = floorTime k + ev (k+1) := by
  unfold floorTime ev
  grind

theorem stage_start (k : Nat) (previous : ∀ j < k, HasPair (2*j+4)) :
    ∃ i, Here i (2*k+2) 2 ∧ floorTime k ≤ clock i ∧ 15*clock i ≤ cap k := by
  induction k with
  | zero => exact ⟨0,⟨rfl,rfl⟩,Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨i,h,l,u⟩ := ih (fun j hj => previous j (by omega))
    obtain ⟨a,b,f,g,y⟩ := previous k (by omega)
    have x := f.1
    have z := g.1
    have ok : ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b=2*k+4 ∧ b≤a ∧ a≤2*k+2 := by
      by_cases le : b ≤ a
      · exact ⟨a,b,f,g,y,le,by omega⟩
      exact ⟨b,a,g,f,by omega,by omega,by omega⟩
    obtain ⟨j,hj,v,w⟩ := success_bound _ _ _ k h (by decide) rfl ok
    rw [floor_step,cap_step,success_formula,show 2*(k+1)+2=2*k+4 by omega]
    have a := start_charge k
    exact ⟨j,hj,by omega,by omega⟩

theorem cap_ineq (k : Nat) :
    96*(cap k + 15*(failureCharge k+24)) ≤ 90*(2*k+7)^5 := by
  have e : 90*(2*k+7)^5 = 96*(cap k + 15*(failureCharge k+24)) +
      1440*k^4 + 35520*k^3 + 264240*k^2 + 853860*k + 711990 := by
    unfold cap failureCharge
    grind
  omega

-- A single even time. At this parity a failure signals B, never M.
def deadline (n : Nat) := 2*((n+3)^5/192)

theorem deadline_mono {n m : Nat} (e : n ≤ m) : deadline n ≤ deadline m := by
  unfold deadline
  have h := Nat.pow_le_pow_left (show n+3≤m+3 by omega) 5
  omega

theorem deadline_bound (k i : Nat) (h : 15*clock i ≤ cap k + 15*failureCharge k) :
    (checkpoint i).time + 2 ≤ deadline (2*k+4) := by
  have z := cap_ineq k
  unfold clock at h
  unfold deadline
  rw [show 2*k+4+3=2*k+7 by omega]
  omega

theorem failure_signal (k : Nat) (good : ∀ j < k, HasPair (2*j+4))
    (bad : ¬ HasPair (2*k+4)) :
    ∃ i, Here i 1 (2*k+3) ∧ floorTime (k+1) ≤ clock i ∧
      (checkpoint i).time+2 ≤ deadline (2*k+4) := by
  obtain ⟨i,h,l,u⟩ := stage_start k good
  obtain ⟨j,hj,v,w⟩ := failure_bound _ _ _ k h (by decide) (by omega) rfl bad
  have a := start_charge k
  rw [floor_step]
  refine ⟨j,hj,by omega,deadline_bound k j ?_⟩
  rw [failure_formula]
  omega

theorem finite_threshold (k : Nat) (x : Int) (lo : 2*(k : Int)+8 ≤ x)
    (hi : x ≤ 2*(k : Int)+9) :
    Scanned (deadline (2*k+4)) x ↔ CorrectThrough k := by
  constructor
  · rintro ⟨t,_,m,h,r⟩
    exact (threshold k x lo hi).mp ⟨t,m,h,r⟩
  intro g
  obtain ⟨i,⟨a,b⟩,_,z⟩ := stage_start (k+1) (fun j h => g j (by omega))
  have e : successCharge k ≤ failureCharge k := by
    unfold successCharge failureCharge
    omega
  rw [cap_step] at z
  have v := deadline_bound k i (by omega)
  obtain ⟨t,lt,w⟩ := (footprint i x).mpr (by omega)
  exact ⟨t,by omega,w⟩

end GoldbachBounce.Clock
