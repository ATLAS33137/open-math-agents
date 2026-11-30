import A395008IntegralRotation

set_option backward.isDefEq.respectTransparency false
namespace A395008QuaternionLift
open Quaternion

/-- An alternate splitting prime strictly smaller than n and coprime to n+1. -/
theorem small_alternate_prime {n : ℕ} (hl : 9<n) (hs : Squarefree n) (he : n%8≠7)
    (hm : n%3=1) : ∃ t p : ℕ, (t=2 ∨ t=3) ∧ p.Prime ∧ 3<p ∧ p<n ∧
      ¬p ∣ n+1 ∧ p ∣ n+t^2 := by
  have h4 := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  have aux (s : ℕ) (hs : 1<s) (hodd : s%2=1) (hlt : s<n) :
      ∃ p, p.Prime ∧ p≠2 ∧ p<n ∧ p∣s := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : s≠1)
    have hps := Nat.le_of_dvd (by omega) hd
    exact ⟨p,hp,by rintro rfl; omega,by omega,hd⟩
  by_cases h : n%2=0
  · let s := (n+4)/2
    obtain ⟨p,hp,h2,hlt,hd⟩ := aux s (by dsimp [s]; omega)
      (by dsimp [s]; omega) (by dsimp [s]; omega)
    have hz : p∣n+4 := hd.trans ⟨2,by dsimp [s]; omega⟩
    have h3 : p≠3 := by rintro rfl; omega
    refine ⟨2,p,Or.inl rfl,hp,by have := hp.two_le; omega,hlt,?_,hz⟩
    intro hf
    have diff : p∣3 := by simpa using Nat.dvd_sub hz hf
    have := Nat.le_of_dvd (by decide : 0<3) diff
    have := hp.two_le; omega
  · have auxOdd : ∃ s, 1<s ∧ s%2=1 ∧ s<n ∧ s∣n+9 := by
      by_cases h1 : n%4=1
      · exact ⟨(n+9)/2,by omega,by omega,by omega,2,by omega⟩
      · exact ⟨(n+9)/4,by omega,by omega,by omega,4,by omega⟩
    obtain ⟨s,hs',ho,hlt,hd⟩ := auxOdd
    obtain ⟨p,hp,h2,hslt,hps⟩ := aux s hs' ho hlt
    have hz := hps.trans hd
    have h3 : p≠3 := by rintro rfl; omega
    refine ⟨3,p,Or.inr rfl,hp,by have := hp.two_le; omega,hslt,?_,hz⟩
    intro hf
    have diff : p∣8 := by simpa using Nat.dvd_sub hz hf
    have htwo := hp.dvd_of_dvd_pow (show p∣2^3 from diff)
    have := Nat.le_of_dvd (by decide : 0<2) htwo
    have := hp.two_le; omega

/-- Normalization by the inverse of the chosen modular square root reduces
the general eigenvalue t to the already verified eigenvalue 1 construction. -/
theorem integral_at_root {n p t : ℕ} (hp : p.Prime) (hpl : 3<p) (ht : 0<t) (htp : t<p)
    (hd : p∣n+t^2) (v : Q) (hv : v.re=0) (hn : normSq v=n) :
    ∃ q w : Q, normSq q=p ∧ red p q*red p v=((t:ZMod p):ℍ[ZMod p])*red p q ∧
      q*v*star q=(p:Q)*w ∧ w.re=0 ∧ normSq w=n := by
  let : Fact p.Prime := ⟨hp⟩
  have t0 : (t:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt ht htp ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let a : ℤ := ((t:ZMod p)⁻¹).val
  have ha : (a:ZMod p)=(t:ZMod p)⁻¹ := by simp [a]
  let u : Q := (a:Q)*v
  have H : normSq u=a^2*n := by simp [u,map_mul,normSq_intCast,hn]
  have hz : p∣(normSq u).toNat+1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).1
    rw [Nat.cast_add,Nat.cast_one,←Int.cast_natCast,Int.toNat_of_nonneg normSq_nonneg,H]
    push_cast
    have h := (ZMod.natCast_eq_zero_iff _ p).2 hd
    push_cast at h
    rw [ha]
    field_simp
    linear_combination h
  have ur : u.re=0 := by simp [u,re_mul,hv]
  obtain ⟨q,hq,hU⟩ := eigen_exists hp hpl u ur hz
  have hur : red p u=((a:ZMod p):ℍ[ZMod p])*red p v := by simp [u]
  rw [hur,←mul_assoc,←Quaternion.coe_commutes, mul_assoc] at hU
  have hE := congrArg (fun b : ℍ[ZMod p] => ((t:ZMod p):ℍ[ZMod p])*b) hU
  change ((t:ZMod p):ℍ[ZMod p])*(((a:ZMod p):ℍ[ZMod p])*(red p q*red p v))=_ at hE
  rw [←mul_assoc,←Quaternion.coe_mul,ha,mul_inv_cancel₀ t0] at hE
  simp only [Quaternion.coe_one,one_mul] at hE
  have hr : red p (q*v*star q)=0 := by
    rw [red_mul,red_mul,hE,mul_assoc,←red_mul,self_mul_star,hq]
    change ((t:ZMod p):ℍ[ZMod p])*red p ((p:ℤ):Q)=0
    rw [red_scalar]; simp
  obtain ⟨w,hw⟩ := div_of_red hr
  have hw' : q*v*star q=(p:Q)*w := by simpa using hw
  have nn := congrArg (fun b : Q => normSq b) hw'
  simp only [map_mul,normSq_star,hq,hn,normSq_natCast] at nn
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have nw : normSq w=n := by apply mul_left_cancel₀ (pow_ne_zero 2 hp0); linear_combination -nn
  have r := congrArg QuaternionAlgebra.re hw'
  have realId : (q*v*star q).re=normSq q*v.re := by
    simp [re_mul,imI_mul,imJ_mul,imK_mul,normSq_def']; ring
  rw [realId,hv] at r
  simp [re_mul,hp.ne_zero] at r
  exact ⟨q,w,hq,hE,hw',r,nw⟩

/-- A prime norm below a squarefree radius rules out a commuting quaternion. -/
theorem no_commuting {p n : ℕ} (hp : p.Prime) (hlt : p<n) (hs : Squarefree n)
    {q v : Q} (hq : normSq q=p) (hv : v.re=0) (hn : normSq v=n) : q*v≠v*q := by
  intro h
  have i := congrArg QuaternionAlgebra.imI h
  have j := congrArg QuaternionAlgebra.imJ h
  have k := congrArg QuaternionAlgebra.imK h
  simp [imI_mul,imJ_mul,imK_mul,hv] at i j k
  have hi : q.imJ*v.imK-q.imK*v.imJ=0 := by linarith only [i]
  have hj : q.imK*v.imI-q.imI*v.imK=0 := by linarith only [j]
  have hk : q.imI*v.imJ-q.imJ*v.imI=0 := by linarith only [k]
  let d := q.imI*v.imI+q.imJ*v.imJ+q.imK*v.imK
  have dsq : d^2=(n:ℤ)*(p-q.re^2) := by
    rw [←hn,←hq,normSq_def',normSq_def',hv]
    dsimp [d]
    linear_combination -(q.imJ*v.imK-q.imK*v.imJ)*hi -
      (q.imK*v.imI-q.imI*v.imK)*hj - (q.imI*v.imJ-q.imJ*v.imI)*hk
  obtain ⟨a,ha⟩ := (Int.squarefree_natCast.mpr hs).isRadical 2 d ⟨_,dsq⟩
  have nn : (0:ℤ)<n := by have := hp.pos; omega
  have eq : (n:ℤ)*a^2=p-q.re^2 := by
    apply mul_left_cancel₀ nn.ne'
    rw [ha] at dsq
    linear_combination dsq
  have a0 : a=0 := by
    by_contra! h
    have hpos := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg q.re,mul_nonneg nn.le (show 0≤a^2-1 by omega),
      (show (p:ℤ)<n by exact_mod_cast hlt)]
  rw [a0] at eq
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨q.re,by nlinarith⟩

/-- The same alternate prime gives a genuinely different signed integer
vector for every representation of this radius. -/
theorem alternate_lift {n : ℕ} (hl : 9<n) (hs : Squarefree n) (he : n%8≠7)
    (hm : n%3=1) : ∃ t p : ℕ, (t=2 ∨ t=3) ∧ p.Prime ∧ 3<p ∧ p<n ∧ ¬p∣n+1 ∧
      ∀ v : Q, v.re=0 → normSq v=n → ∃ q w : Q, normSq q=p ∧
        red p q*red p v=((t:ZMod p):ℍ[ZMod p])*red p q ∧ q*v*star q=(p:Q)*w ∧
        w.re=0 ∧ normSq w=n ∧ w≠v := by
  obtain ⟨t,p,ht,hp,hpl,hlt,hcop,hd⟩ := small_alternate_prime hl hs he hm
  refine ⟨t,p,ht,hp,hpl,hlt,hcop,?_⟩
  intro v hv hn
  obtain ⟨q,w,hq,hE,hw,hr,hnw⟩ := integral_at_root hp hpl (by omega) (by omega) hd v hv hn
  refine ⟨q,w,hq,hE,hw,hr,hnw,?_⟩
  intro same
  subst w
  apply no_commuting hp hlt hs hq hv hn
  have sqn : star q*q=(p:Q) := by rw [star_mul_self,hq]; rfl
  have hp0 : (p:Q)≠0 := by intro h; have := congrArg QuaternionAlgebra.re h; simp [hp.ne_zero] at this
  apply mul_left_cancel₀ hp0
  calc
    (p:Q)*(q*v)=q*v*(p:Q) := Nat.cast_comm _ _
    _ = q*v*(star q*q) := by rw [sqn]
    _ = (p:Q)*(v*q) := by rw [←mul_assoc,hw,mul_assoc]

end A395008QuaternionLift
