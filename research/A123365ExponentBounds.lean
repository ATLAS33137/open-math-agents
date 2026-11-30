import A123365TwoPrime
import Mathlib.Data.Nat.Prime.Int

namespace A123365ExponentBounds
open OMA.S_oeis_a123365 A123365TwoPrime

def denom (x : ℤ) := x^2+x+1
def slope (p q r : ℤ) := p*denom q*denom r-(p+2)*q^2*r^2
def resultant (p q r u v : ℤ) :=
  denom q*denom r*(p*(p+2)*u*v-2*slope p q r)

private theorem divides_no {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pm : p%3=1) (qm : q%3=2) (rm : r%3=2) : ¬(p:ℤ) ∣ 4*(q:ℤ)^2*(r:ℤ)^2 := by
  intro h
  have h' : p∣4*q^2*r^2 := by exact_mod_cast h
  have noQ : ¬p∣q := fun h => (show p≠q by omega) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have noR : ¬p∣r := fun h => (show p≠r by omega) ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have no2 : ¬p∣2 := fun h => (show p≠2 by omega) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [show (4:ℕ)=2*2 by decide,pow_two,pow_two] at h'
  simp only [hp.dvd_mul,no2,noQ,noR,or_self] at h'

private theorem abs_bound {k x t w : ℤ} (hk : k≠0)
    (hd : k*x-t ∣ w) (hw : w≠0) : x.natAbs ≤ w.natAbs+t.natAbs := by
  have h := Int.natAbs_le_of_dvd_ne_zero hd hw
  have h' := Int.natAbs_add_le (k*x-t) t
  rw [sub_add_cancel,Int.natAbs_mul] at h'
  have pos : 1≤k.natAbs := by exact Int.natAbs_pos.mpr hk
  nlinarith only [h,h',Nat.mul_le_mul_right x.natAbs pos]

/-- Explicit finite exponent bounds for each pair of primes and exponent residue classes. -/
theorem bounds {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pm : p%3=1) (qm : q%3=2) (rm : r%3=2) (hne : q≠r)
    (he : (p+2)*cubes (q^a*r^b)=p*(q^a*r^b)+2) :
    let u : ℤ := correction q a
    let v : ℤ := correction r b
    let w := resultant p q r u v
    q^a ≤ w.natAbs+((p+2:ℤ)*r^2*u).natAbs ∧
    r^b ≤ w.natAbs+((p+2:ℤ)*q^2*v).natAbs := by
  dsimp only
  let u : ℤ := correction q a
  let v : ℤ := correction r b
  let k := slope p q r
  let w := resultant p q r u v
  let Q : ℤ := q^a
  let R : ℤ := r^b
  let A : ℤ := (p+2:ℤ)*r^2*u
  let B : ℤ := (p+2:ℤ)*q^2*v
  have cop := (Nat.coprime_primes hq hr).mpr hne
  rw [L3_cubes_mul _ _ ((cop.pow_left a).pow_right b)] at he
  have eq : ((p:ℤ)+2)*(cubes (q^a)* (cubes (r^b):ℤ))=p*(Q*R)+2 := by
    dsimp [Q,R]; exact_mod_cast he
  have f : denom q*(cubes (q^a):ℤ)=(q:ℤ)^2*Q+u := by
    dsimp [denom,Q,u]; exact_mod_cast closed_count q a hq qm
  have g : denom r*(cubes (r^b):ℤ)=(r:ℤ)^2*R+v := by
    dsimp [denom,R,v]; exact_mod_cast closed_count r b hr rm
  have main : ((p:ℤ)+2)*(((q:ℤ)^2*Q+u)*((r:ℤ)^2*R+v))=(p*(Q*R)+2)*(denom q*denom r) := by
    rw [← f,← g,← eq]; ring
  have fac : (k*Q-A)*(k*R-B)=w := by
    dsimp [A,B,k,w,resultant,slope]
    linear_combination -(p*denom q*denom r-((p:ℤ)+2)*q^2*r^2)*main
  have no := divides_no hp hq hr pm qm rm
  have hk : k≠0 := by
    intro z
    apply no
    refine ⟨2*(denom q*denom r-(q:ℤ)^2*r^2),?_⟩
    dsimp [k,slope] at z
    linear_combination -2*z
  have hw : w≠0 := by
    have sq : 0<denom q := by dsimp [denom]; positivity
    have sr : 0<denom r := by dsimp [denom]; positivity
    refine mul_ne_zero (mul_ne_zero sq.ne' sr.ne') ?_
    intro z
    apply no
    refine ⟨2*(denom q*denom r-(q:ℤ)^2*r^2)-((p:ℤ)+2)*u*v,?_⟩
    dsimp [slope] at z
    linear_combination z
  have X := abs_bound (t:=A) (x:=Q) hk (Dvd.intro _ fac) hw
  have Y := abs_bound (t:=B) (x:=R) hk
    (Dvd.intro _ ((mul_comm _ _).trans fac)) hw
  simpa [Q,R,w,A,B,u,v,Int.natAbs_pow] using And.intro X Y

#print axioms bounds
end A123365ExponentBounds
