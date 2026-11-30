import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace A395008Squarefree
def Rep (n x y z : ℤ) : Prop := 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n
def Narrow (n : ℤ) : Prop := ∃ x y z, Rep n x y z ∧ 2*(x-z)^2 ≤ n

private theorem sortedWitness {n a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2=n) (hab : 2*(a-b)^2≤n) (hac : 2*(a-c)^2≤n) (hbc : 2*(b-c)^2≤n) :
    Narrow n := by
  rcases le_total a b with h|h <;> rcases le_total b c with i|i <;> rcases le_total a c with j|j
  all_goals first
    | exact ⟨a,b,c,⟨hc,by omega,by omega,hn⟩,hac⟩
    | exact ⟨a,c,b,⟨hb,by omega,by omega,by linarith⟩,hab⟩
    | exact ⟨b,a,c,⟨hc,by omega,by omega,by linarith⟩,hbc⟩
    | exact ⟨b,c,a,⟨ha,by omega,by omega,by linarith⟩,by nlinarith [hab]⟩
    | exact ⟨c,a,b,⟨hb,by omega,by omega,by linarith⟩,by nlinarith [hbc]⟩
    | exact ⟨c,b,a,⟨ha,by omega,by omega,by linarith⟩,by nlinarith [hac]⟩

private theorem geom {n x y z : ℤ} (hr : Rep n x y z) (h : ¬ Narrow n) :
    y+z < x ∧ 3*z ≤ x ∧ 2*(y+z)^2≤n := by
  obtain ⟨hz,hzy,hyx,hn⟩ := hr
  have hbad : n < 2*(x-z)^2 := lt_of_not_ge fun hw => h ⟨x,y,z,⟨hz,hzy,hyx,hn⟩,hw⟩
  have hnon : 0≤x-z := by omega
  have hsum : y+z < x := by
    by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ y-(x-z) by omega) (show 0 ≤ y+(x-z) by omega),sq_nonneg z,
      mul_nonneg hz (show 0 ≤ 2*x-z by omega)]
  have hsmall : 3*z ≤ x := by
    by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ 3*z-x by omega) (show 0 ≤ x+z by omega),
      mul_nonneg hz (show 0 ≤ 2*x-3*z by omega), sq_nonneg y]
  refine ⟨hsum,hsmall,?_⟩
  nlinarith [mul_nonneg hz (show 0 ≤ 4*(x-y)-2*z by omega)]

private theorem smallDiff {n x y z d : ℤ} (hr : Rep n x y z) (h : ¬ Narrow n)
    (hl : -2*x ≤ 3*d) (hu : 3*d ≤ 3*(y+z)) : 2*d^2≤n := by
  obtain ⟨_,_,hbound⟩ := geom hr h
  obtain ⟨hz,hzy,hyx,hn⟩ := hr
  by_cases hd : 0 ≤ d
  · nlinarith [mul_nonneg (show 0 ≤ y+z-d by omega) (show 0 ≤ y+z+d by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ 2*x+3*d by omega) (show 0 ≤ 2*x-3*d by omega),
      sq_nonneg x,sq_nonneg y,sq_nonneg z]

private theorem opposite {n x y z t : ℤ} (hr : Rep n x y z) (h : ¬ Narrow n)
    (ht : t=z ∨ t= -z) (hd : 3 ∣ x-y+t) : False := by
  obtain ⟨hg,hs,_⟩ := geom hr h
  obtain ⟨hz,hzy,hyx,hn⟩ := hr
  have ht2 : t^2=z^2 := by rcases ht with rfl|rfl <;> ring
  have htb : -z≤t ∧ t≤z := by rcases ht with rfl|rfl <;> omega
  obtain ⟨k,hk⟩ := hd
  let a := x-2*k
  let b := y+2*k
  let c := 2*k-t
  have ha : 3*a=x+2*y-2*t := by dsimp [a]; omega
  have hb : 3*b=2*x+y+2*t := by dsimp [b]; omega
  have hc : 3*c=2*x-2*y-t := by dsimp [c]; omega
  have hv : a^2+b^2+c^2=n := by
    dsimp [a,b,c]
    have he : k*(x-y+t) = k*(3*k) := congrArg (fun v : ℤ => k*v) hk
    nlinarith
  have rep : Rep n x y z := ⟨hz,hzy,hyx,hn⟩
  apply h
  apply sortedWitness (by omega : 0≤a) (by omega : 0≤b) (by omega : 0≤c) hv
  · have hh : -2*x ≤ 3*(a-b) ∧ 3*(a-b) ≤ 2*x := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2*x+3*(a-b) by omega) (show 0 ≤ 2*x-3*(a-b) by omega),
      sq_nonneg x,sq_nonneg y,sq_nonneg z]
  · exact smallDiff rep h (by omega) (by omega)
  · exact smallDiff rep h (by omega) (by omega)

private theorem residues {n x y z : ℤ} (hm : n%3=2) (hr : Rep n x y z) (h : ¬Narrow n) :
    3 ∣ z ∧ 3 ∣ x+y := by
  have hp : ¬3 ∣ x-y+z := opposite hr h (Or.inl rfl)
  have hn' : ¬3 ∣ x-y-z := by simpa [sub_eq_add_neg] using (opposite hr h (Or.inr rfl) : ¬3 ∣ x-y+(-z))
  have hn := hr.2.2.2
  have he : ((x%3)*(x%3) + (y%3)*(y%3) + (z%3)*(z%3))%3=2 := by
    rw [← hm, ← hn, sq, sq, sq]
    simp [Int.add_emod,Int.mul_emod]
  have ex : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have ey : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have ez : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases ex with ex|ex|ex <;> rcases ey with ey|ey|ey <;> rcases ez with ez|ez|ez <;>
    simp only [ex,ey,ez] at he <;> omega

private theorem third {n x y z t : ℤ} (hm : n%3=2) (hr : Rep n x y z) (h : ¬Narrow n)
    (ht : t=z ∨ t= -z) : ∃ a b c, Rep n a b c ∧ (3*c = -x+2*y+2*t ∨ 3*c = -(-x+2*y+2*t)) := by
  obtain ⟨hg,hs,_⟩ := geom hr h
  obtain ⟨hz3,hxy⟩ := residues hm hr h
  obtain ⟨hz,hzy,hyx,hn⟩ := hr
  have ht2 : t^2=z^2 := by rcases ht with rfl|rfl <;> ring
  have htb : -z≤t ∧ t≤z := by rcases ht with rfl|rfl <;> omega
  obtain ⟨k,hk⟩ : 3 ∣ x+y+t := by rcases ht with rfl|rfl <;> omega
  let a := 2*k-t
  let b := 2*k-y
  let c := 2*k-x
  have ha : 3*a=2*x+2*y-t := by dsimp [a]; omega
  have hb : 3*b=2*x-y+2*t := by dsimp [b]; omega
  have hc : 3*c= -x+2*y+2*t := by dsimp [c]; omega
  have hv : a^2+b^2+c^2=n := by
    dsimp [a,b,c]
    have he : k*(x+y+t) = k*(3*k) := congrArg (fun v : ℤ => k*v) hk
    nlinarith
  by_cases hh : 0≤c
  · exact ⟨a,b,c,⟨hh,by omega,by omega,hv⟩,Or.inl hc⟩
  · exact ⟨a,b,-c,⟨by omega,by omega,by omega,by nlinarith [hv]⟩,Or.inr (by omega)⟩

private theorem higher {n : ℤ} (hm : n%3=2) (h : ¬Narrow n) (k : ℕ)
    (ih : ∀ x y z, Rep n x y z → (3:ℤ)^k ∣ z) {x y z : ℤ} (hr : Rep n x y z)
    {t : ℤ} (ht : t=z ∨ t= -z) : (3:ℤ)^(k+1) ∣ -x+2*y+2*t := by
  obtain ⟨a,b,c,rep,hc⟩ := third hm hr h ht
  obtain ⟨v,hv⟩ := ih a b c rep
  rcases hc with hc|hc
  · refine ⟨v,?_⟩
    rw [← hc,hv,pow_succ]; ring
  · refine ⟨-v,?_⟩
    have hd : -x+2*y+2*t = -(3*c) := by omega
    rw [hd,hv,pow_succ]; ring

private theorem allPowers {n : ℤ} (hm : n%3=2) (h : ¬Narrow n) (k : ℕ) :
    ∀ x y z, Rep n x y z → (3:ℤ)^k ∣ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z hr
    have hplus := higher hm h k ih hr (Or.inl rfl)
    have hminus := higher hm h k ih hr (Or.inr rfl)
    have hd := dvd_sub hplus hminus
    have hx : (3:ℤ)^(k+1) ∣ 4*z := by
      rw [show 4*z = (-x+2*y+2*z) - (-x+2*y+2*(-z)) by ring]
      exact hd
    have cop : IsCoprime (3:ℤ) 4 := ⟨-1,1,by decide⟩
    exact cop.pow_left.dvd_of_dvd_mul_left hx

private theorem allZero {n : ℤ} (hm : n%3=2) (h : ¬Narrow n) {x y z : ℤ} (hr : Rep n x y z) :
    z=0 := by
  have hz := hr.1
  by_contra hne
  have hzpos : 0 < z := by omega
  have le := Int.le_of_dvd hzpos (allPowers hm h z.toNat x y z hr)
  have grow (k : ℕ) : (k : ℤ) < (3 : ℤ)^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hp : 0 < (3:ℤ)^k := by positivity
      omega
  have hg := grow z.toNat
  omega

/-- Any represented integer in the residue class 2 modulo 3 has a narrow
representation, unless it is five times a square. -/
theorem narrow_or_five_square {n x y z : ℤ} (hm : n%3=2) (hr : Rep n x y z) :
    Narrow n ∨ ∃ s : ℤ, n=5*s^2 := by
  by_cases h : Narrow n
  · exact Or.inl h
  right
  obtain ⟨a,b,c,rep,hc⟩ := third hm hr h (Or.inl rfl)
  have hz := allZero hm h hr
  have hc0 := allZero hm h rep
  have hx : x=2*y := by rcases hc with hc|hc <;> omega
  refine ⟨y,?_⟩
  have hn := hr.2.2.2
  rw [hx,hz] at hn
  nlinarith

private theorem orderedOfNat {n a b c : ℕ} (hn : n=a^2+b^2+c^2) : ∃ x y z, Rep (n:ℤ) x y z := by
  have eqn : (n:ℤ)=(a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2 := by exact_mod_cast hn
  rcases le_total a b with h|h <;> rcases le_total b c with i|i <;> rcases le_total a c with j|j
  all_goals first
    | exact ⟨a,b,c,⟨by positivity,by omega,by omega,by linarith⟩⟩
    | exact ⟨a,c,b,⟨by positivity,by omega,by omega,by linarith⟩⟩
    | exact ⟨b,a,c,⟨by positivity,by omega,by omega,by linarith⟩⟩
    | exact ⟨b,c,a,⟨by positivity,by omega,by omega,by linarith⟩⟩
    | exact ⟨c,a,b,⟨by positivity,by omega,by omega,by linarith⟩⟩
    | exact ⟨c,b,a,⟨by positivity,by omega,by omega,by linarith⟩⟩

/-- The input theorem is exactly the signature of the merged theorem
`threeSquaresNat` in the venue proof oeis-a275675.R1.H1. The first hypothesis
on n is Mathlib's defining predicate for `Squarefree n`, unfolded once. -/
theorem squarefree_two_mod_three
    (threeSquaresNat : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4^a*(8*b+7)) →
      ∃ x y z : ℕ, n=x^2+y^2+z^2)
    {n : ℕ} (hsf : ∀ t : ℕ, t*t ∣ n → IsUnit t) (hsize : 5<n) (h8 : n%8≠7) (hm : n%3=2) :
    ∃ x y z : ℕ, z≤y ∧ y≤x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n := by
  have hexcl : ∀ a b : ℕ, n ≠ 4^a*(8*b+7) := by
    intro a b he
    cases a with
    | zero => simp at he; omega
    | succ a =>
      have hd : 2*2 ∣ n := ⟨4^a*(8*b+7), by rw [he, pow_succ]; ring⟩
      have hu := Nat.isUnit_iff.mp (hsf 2 hd)
      omega
  obtain ⟨a,b,c,habc⟩ := threeSquaresNat n hexcl
  obtain ⟨x,y,z,rep⟩ := orderedOfNat habc
  have him : (n:ℤ)%3=2 := by exact_mod_cast hm
  rcases narrow_or_five_square him rep with ⟨u,v,w,ru,hw⟩ | ⟨s,hs⟩
  · obtain ⟨hw0,hwv,hvu,hn⟩ := ru
    refine ⟨u.toNat,v.toNat,w.toNat,by omega,by omega,?_,?_⟩
    · have hu : (u.toNat : ℤ) = u := by omega
      have hv : (v.toNat : ℤ) = v := by omega
      have hwc : (w.toNat : ℤ) = w := by omega
      exact_mod_cast (show (n:ℤ)=(u.toNat:ℤ)^2+(v.toNat:ℤ)^2+(w.toNat:ℤ)^2 by rw [hu,hv,hwc,hn])
    · have he : (↑(u.toNat-w.toNat) : ℤ)=u-w := by omega
      have hh : 148*(u-w)^2 ≤ 81*(n:ℤ) := by nlinarith [sq_nonneg (u-w)]
      exact_mod_cast (he ▸ hh : 148*((u.toNat-w.toNat : ℕ):ℤ)^2≤81*(n:ℤ))
  · have he : n=5*s.natAbs^2 := by
      have eq := congrArg Int.natAbs hs
      simpa [Int.natAbs_mul, Int.natAbs_pow] using eq
    have hd : s.natAbs*s.natAbs ∣ n := ⟨5,by rw [he]; ring⟩
    have hu := Nat.isUnit_iff.mp (hsf _ hd)
    simp [hu] at he
    omega

end A395008Squarefree
#print axioms A395008Squarefree.squarefree_two_mod_three
