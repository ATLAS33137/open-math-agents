import A123365DiagonalResidues

namespace A123365FifthDiagonal
open OMA.S_oeis_a123365 A123365TwoPrime A123365BothTwo

/-- Explicit local cube count at exponent five, without natural-number subtraction. -/
theorem local_five {q : ℕ} (hq : q.Prime) (hm : q%3=2) :
    cubes (q^5)+q^4+q=q^5+q^2+1 := by
  have h := closed_count q 5 hq hm
  norm_num [correction] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0<q^2+q+1 by omega)
  linear_combination h

/-- Two positive integer coefficients, and the exact short equations
they satisfy, for a fifth-power diagonal solution. -/
theorem certificate {p q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hpp : p.Prime) (hp : p%3=1) (hpc : p<2*q)
    (e : (p+2)*cubes (q^5*r^5)=p*(q^5*r^5)+2) :
    ∃ K D : ℕ, K%12=8 ∧ D%24=22 ∧
      K*r^5+2*(r^2+r+1)=(p+2)*cubes (q^5)*(r^2+1) ∧
      D*q^5=(q^2+q+1)*K+(p+2)*r^2*(q^2+1) ∧
      p*(q^2+q+1)*(r^2+r+1)=(p+2)*q^2*r^2+D := by
  let A := q^2+q+1
  let B := r^2+r+1
  let X := q^5
  let Y := r^5
  let C := cubes X
  let P := p+2
  have s24 := prime_residues hq hr hq3 hr3 hlo hlt hpp hp hpc (a:=5) (b:=5) (by decide) (by decide) e
  have q2 : q%2=1 := by have := hq.eq_two_or_odd; omega
  have r2 : r%2=1 := by have := hr.eq_two_or_odd; omega
  have p2 : p%2=1 := by have := hpp.eq_two_or_odd; omega
  have f := closed_count q 5 hq hq3
  have g := closed_count r 5 hr hr3
  norm_num [correction] at f g
  change A*C=q^2*X+(q^2+1) at f
  change B*cubes Y=r^2*Y+(r^2+1) at g
  have w := e
  rw [L3_cubes_mul _ _ (((Nat.coprime_primes hq hr).2 hlt.ne).pow_left 5 |>.pow_right 5)] at w
  change P*(C*cubes Y)=p*(X*Y)+2 at w
  have eq1 : (p*X*B)*Y+2*B=(P*C*r^2)*Y+P*C*(r^2+1) := by
    linear_combination P*C*g-B*w
  have C3 : 3≤C := by
    have u := local_five hq hq3
    change C+q^4+q=q^5+q^2+1 at u
    have h1 := Nat.pow_le_pow_right hq.pos (show 4≤5 by decide)
    have h2 := Nat.mul_le_mul_left q hlo
    nlinarith only [u,h1,h2,hlo]
  have Bbound : B≤2*r^2 := by dsimp [B]; nlinarith only [Nat.mul_le_mul_left r (show 2≤r by omega),hlt,hlo]
  have pcap : 2≤P := by dsimp [P]; omega
  have cpos : 2*B<P*C*(r^2+1) := by
    have h := Nat.mul_le_mul_right (r^2+1) (Nat.mul_le_mul pcap C3)
    omega
  have hlk : P*C*r^2≤p*X*B := by
    by_contra! h
    have := Nat.mul_le_mul_right Y h.le
    omega
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le hlk
  have exK : K*Y+2*B=P*C*(r^2+1) := by rw [hK,Nat.add_mul] at eq1; omega
  have eq2 : (p*A*B)*X=(P*q^2*r^2)*X+(A*K+P*r^2*(q^2+1)) := by
    linear_combination A*hK+P*r^2*f
  have hld : P*q^2*r^2≤p*A*B := by
    by_contra! h
    have h' := Nat.mul_lt_mul_of_pos_right h (pow_pos hq.pos 5)
    change p*A*B*X<P*q^2*r^2*X at h'
    omega
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hld
  have exD : D*X=A*K+P*r^2*(q^2+1) := by rw [hD,Nat.add_mul] at eq2; omega
  have i24 : q%24=5 ∨ q%24=11 ∨ q%24=17 ∨ q%24=23 := by omega
  have p12 : p%12=1 ∨ p%12=7 := by omega
  have Hc := congrArg (fun n : ℕ => n%12) (local_five hq hq3)
  have klin := congrArg (fun n : ℕ => n%12) hK
  have dlin := congrArg (fun n : ℕ => n%24) hD
  have hqr12 : r%12=q%12 := by omega
  have q12 : q%12=5 ∨ q%12=11 := by omega
  have lowK : K%12=8 := by
    dsimp only [B,X,P,C] at klin
    rcases q12 with hq12|hq12 <;> rcases p12 with hp12|hp12 <;>
      simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hqr12,hq12,hp12] at klin Hc <;> omega
  have lowD : D%24=22 := by
    dsimp only [A,B,P] at dlin
    rcases i24 with H|H|H|H <;>
      simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,←s24,H] at dlin <;> omega
  exact ⟨K,D,lowK,lowD,exK,exD,hD⟩

private theorem fifth_le (q : ℕ) (hq : q.Prime) (hm : q%3=2) : cubes (q^5)≤q^5 := by
  have h := local_five hq hm
  have hh := Nat.pow_le_pow_right hq.pos (show 2≤4 by decide)
  have := hq.one_lt
  omega

private theorem scale_bound {q r : ℕ} (hq : 11≤q) (hr : q≤r) :
    2*q*(q^2+q+1)*(r^2+1)<3*r^5 := by
  have h1 : 10*(q^2+q+1)≤11*q^2 := by nlinarith only [Nat.mul_le_mul_left q hq,hq]
  have h2 : 10*(r^2+1)≤11*r^2 := by nlinarith only [Nat.pow_le_pow_left (show 11≤r by omega) 2]
  have h3 := Nat.mul_le_mul_left (2*q) (Nat.mul_le_mul h1 h2)
  have h4 := Nat.mul_le_mul_right (r^2) (Nat.pow_le_pow_left hr 3)
  have pos := pow_pos (show 0<r by omega) 5
  nlinarith only [h3,h4,pos]

/-- Every surviving fifth-power diagonal lies in a strict two-sided
region: its larger prime exceeds three times the smaller, but is below
two thirds of its square. -/
theorem prime_region {p q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hpp : p.Prime) (hp : p%3=1) (hpc : p<2*q)
    (e : (p+2)*cubes (q^5*r^5)=p*(q^5*r^5)+2) :
    3*q<r ∧ 3*r<2*q^2 := by
  obtain ⟨K,D,km,dm,eK,eD,_⟩ := certificate hq hr hq3 hr3 hlo hlt hpp hp hpc e
  have k8 : 8≤K := by omega
  have d22 : 22≤D := by omega
  have P : p+2≤2*q := by omega
  have C := fifth_le q hq hq3
  have pos : 0<r^2+r+1 := by omega
  have cap := Nat.mul_le_mul_right (r^2+1) (Nat.mul_le_mul P C)
  have Kcap : K*r^5<(2*q*q^5)*(r^2+1) := by omega
  have b := scale_bound hlo hlt.le
  have coeff : (q^2+q+1)*K<3*q^5 := by
    have h1 := Nat.mul_lt_mul_of_pos_left Kcap (show 0<q^2+q+1 by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right b (pow_pos hq.pos 5)
    apply Nat.lt_of_mul_lt_mul_right (a := r^5)
    nlinarith only [h1,h2]
  constructor
  · by_contra! h
    have hsq : 19<q^2 := by nlinarith only [Nat.pow_le_pow_left hlo 2]
    have h1 := Nat.mul_le_mul_right (q^2+1) (Nat.mul_le_mul P (Nat.pow_le_pow_left h 2))
    have h2 := Nat.mul_lt_mul_of_pos_right hsq (pow_pos hq.pos 3)
    have h3 := Nat.mul_le_mul_right (q^5) d22
    nlinarith only [h1,h2,h3,coeff,eD]
  · by_contra! h
    have h1 := Nat.mul_le_mul_right (r^5) k8
    have h2 := Nat.mul_le_mul_right (r^2+1) (Nat.pow_le_pow_left h 3)
    have hh : 27<5*r^2 := by nlinarith only [Nat.pow_le_pow_left (show 11≤r by omega) 2]
    have h3 := Nat.mul_lt_mul_of_pos_right hh (pow_pos hr.pos 3)
    nlinarith only [h1,h2,h3,Kcap]

/-- The equation prime lies strictly above the smaller prime base. -/
theorem middle_prime {p q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hpp : p.Prime) (hp : p%3=1) (hpc : p<2*q)
    (e : (p+2)*cubes (q^5*r^5)=p*(q^5*r^5)+2) : q+1<p := by
  obtain ⟨K,D,_,dm,_,_,hD⟩ := certificate hq hr hq3 hr3 hlo hlt hpp hp hpc e
  have reg := (prime_region hq hr hq3 hr3 hlo hlt hpp hp hpc e).1
  have qsq : 3*(q^2+q+1)≤4*q^2 := by nlinarith only [Nat.mul_le_mul_left q hlo,hlo]
  have rform : 3*(r+1)≤4*r := by omega
  have upper := Nat.mul_le_mul qsq rform
  have grow := Nat.mul_lt_mul_of_pos_right reg (Nat.mul_pos hq.pos hr.pos)
  have lower := Nat.mul_le_mul_right (r^2) hlo
  have size : (q^2+q+1)*(r+1)+r^2<q*r^2 := by nlinarith only [upper,grow,lower]
  have pq : q<p := by
    by_contra! h
    have cmp := Nat.mul_le_mul_right ((q^2+q+1)*(r+1)+(q+1)*r^2) h
    have sz := Nat.mul_lt_mul_of_pos_right size hq.pos
    nlinarith only [cmp,sz,hD]
  omega

/-- Every common divisor of q²−1 and r²−1 must divide the signed
prime difference. This is a variable-modulus obstruction. -/
theorem gcd_restriction {p q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hpp : p.Prime) (hp : p%3=1) (hpc : p<2*q)
    (e : (p+2)*cubes (q^5*r^5)=p*(q^5*r^5)+2) :
    Nat.gcd (q^2-1) (r^2-1) ∣ r-q := by
  let d := Nat.gcd (q^2-1) (r^2-1)
  have hqp := middle_prime hq hr hq3 hr3 hlo hlt hpp hp hpc e
  have gq : d∣q^2-1 := Nat.gcd_dvd_left _ _
  have gr : d∣r^2-1 := Nat.gcd_dvd_right _ _
  have qpos : 0<q^2 := pow_pos hq.pos _
  have rpos : 0<r^2 := pow_pos hr.pos _
  have qeq : q^2-1+1=q^2 := by omega
  have req : r^2-1+1=r^2 := by omega
  have pd : p.Coprime d := by
    apply hpp.coprime_iff_not_dvd.mpr
    intro h
    have H := h.trans gq
    have form : q^2-1=(q-1)*(q+1) := by
      have q1 : q-1+1=q := by omega
      have h := congrArg (fun n : ℕ => n*(q+1)) q1
      nlinarith only [h,qeq,q1]
    rw [form] at H
    rcases hpp.dvd_mul.mp H with H|H
    · have := Nat.le_of_dvd (show 0<q-1 by omega) H; omega
    · have := Nat.le_of_dvd (show 0<q+1 by omega) H; omega
  have base (x : ℕ) (h : d∣x^2-1) (hx : 0<x^2) : (x:ZMod d)^2=1 := by
    have sf := (ZMod.natCast_eq_zero_iff _ _).2 h
    have sum := congrArg (fun n : ℕ => (n:ZMod d)) (show x^2-1+1=x^2 by omega)
    push_cast only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at sum
    rw [sf,zero_add] at sum
    exact sum.symm
  have q1 := base q gq qpos
  have r1 := base r gr rpos
  have localC (s : ℕ) (hs : s.Prime) (hm : s%3=2) (h1 : (s:ZMod d)^2=1) :
      (cubes (s^5):ZMod d)=1 := by
    have h := congrArg (fun n : ℕ => (n:ZMod d)) (local_five hs hm)
    push_cast at h
    rw [show (s:ZMod d)^5=(s^2)^2*s by ring,show (s:ZMod d)^4=(s^2)^2 by ring,h1] at h
    linear_combination h
  have eqn := e
  rw [L3_cubes_mul _ _ (((Nat.coprime_primes hq hr).2 hlt.ne).pow_left 5 |>.pow_right 5)] at eqn
  have eqn' := congrArg (fun n : ℕ => (n:ZMod d)) eqn
  push_cast at eqn'
  rw [localC q hq hq3 q1,localC r hr hr3 r1,show (q:ZMod d)^5=(q^2)^2*q by ring,
    show (r:ZMod d)^5=(r^2)^2*r by ring,q1,r1] at eqn'
  have eqP : (p:ZMod d)*((q:ZMod d)*r)=(p:ZMod d)*1 := by linear_combination -eqn'
  have eqQR := ((ZMod.isUnit_iff_coprime p d).mpr pd).mul_left_cancel eqP
  have qr : (q:ZMod d)=(r:ZMod d) := by
    linear_combination (q:ZMod d)*(-eqQR)+(r:ZMod d)*q1
  apply (Nat.modEq_iff_dvd' hlt.le).mp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp qr

end A123365FifthDiagonal
