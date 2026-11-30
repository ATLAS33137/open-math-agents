import A395008AlternatePrime

set_option backward.isDefEq.respectTransparency false
namespace A395008QuaternionLift
open Quaternion

/-- A cofactor of two converts a prime rotation into a norm-two rotation. -/
theorem cofactor_two {p : ℕ} (hp : p.Prime) (t : ℤ) (v q w : Q) (hv : v.re=0)
    (hn : t^2+normSq v=2*p) (hq : normSq q=p)
    (he : red p q*red p v=((t:ZMod p):ℍ[ZMod p])*red p q)
    (hw : q*v*star q=(p:Q)*w) :
    ∃ u : Q, normSq u=2 ∧ u*v*star u=2*w := by
  let a : Q := (t:Q)-v
  have hz : red p (q*a)=0 := by
    dsimp [a]; rw [red_mul,red_sub,red_scalar,mul_sub,←Quaternion.coe_commutes,he,sub_self]
  obtain ⟨u,hu⟩ := div_of_red hz
  have hu' : q*a=(p:Q)*u := by simpa using hu
  have hN : normSq a=2*p := by
    simp [a,normSq_def',hv] at hn ⊢
    linear_combination hn
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have hpQ : (p:Q)≠0 := by intro h; have := congrArg QuaternionAlgebra.re h; simp [hp.ne_zero] at this
  have nn := congrArg (fun x : Q => normSq x) hu'
  simp only [map_mul,hq,hN,normSq_natCast] at nn
  have norm : normSq u=2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination -nn
  have sqn : star q*q=(p:Q) := by rw [star_mul_self,hq]; rfl
  have comm : w*q=q*v := by
    apply mul_left_cancel₀ hpQ
    calc
      (p:Q)*(w*q)=q*v*(star q*q) := by rw [←mul_assoc,←mul_assoc,hw]
      _ = (p:Q)*(q*v) := by rw [sqn,Nat.cast_comm p (q*v)]
  have av : a*v=v*a := by dsimp [a]; rw [sub_mul,mul_sub,Int.cast_comm]
  have uc : w*u=u*v := by
    apply mul_left_cancel₀ hpQ
    calc
      (p:Q)*(w*u) = w*((p:Q)*u) := by rw [←mul_assoc,←mul_assoc,Nat.cast_comm p w]
      _ = q*v*a := by rw [←hu',←mul_assoc,comm]
      _ = (p:Q)*(u*v) := by rw [mul_assoc,←av,←mul_assoc,hu',mul_assoc]
  have sqU : u*star u=(2:Q) := by rw [self_mul_star,norm]; rfl
  refine ⟨u,norm,?_⟩
  rw [←uc,mul_assoc,sqU]
  noncomm_ring

def Reordered (v w : Q) : Prop :=
  (w.imI^2,w.imJ^2,w.imK^2) ∈
    [(v.imI^2,v.imJ^2,v.imK^2),(v.imI^2,v.imK^2,v.imJ^2),
     (v.imJ^2,v.imI^2,v.imK^2),(v.imJ^2,v.imK^2,v.imI^2),
     (v.imK^2,v.imI^2,v.imJ^2),(v.imK^2,v.imJ^2,v.imI^2)]

private theorem sameSq {x y : ℤ} (h : x=y ∨ x= -y) : x^2=y^2 := by
  rcases h with h|h <;> simp [h]

private theorem norm_two_order (u v w : Q) (hu : normSq u=2) (hw : u*v*star u=2*w) :
    Reordered v w := by
  obtain ⟨a,b,c,d⟩ := u
  rw [normSq_def'] at hu
  change a^2+b^2+c^2+d^2=2 at hu
  have ar (z : ℤ) (h : z^2≤2) : z= -1 ∨ z=0 ∨ z=1 := by
    have hl : -1≤z := by by_contra! ht; nlinarith [mul_nonneg (show 0≤-z-2 by omega) (show 0≤-z+2 by omega)]
    have hh : z≤1 := by by_contra! ht; nlinarith [mul_nonneg (show 0≤z-2 by omega) (show 0≤z+2 by omega)]
    omega
  have ha := ar a (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d])
  have hb := ar b (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d])
  have hc := ar c (by nlinarith [sq_nonneg b,sq_nonneg a,sq_nonneg d])
  have hd := ar d (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg a])
  have two : (2:Q)=⟨2,0,0,0⟩ := by ext <;> decide
  rw [two] at hw
  have i := congrArg QuaternionAlgebra.imI hw
  have j := congrArg QuaternionAlgebra.imJ hw
  have k := congrArg QuaternionAlgebra.imK hw
  dsimp [Reordered]
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> norm_num at hu
  all_goals
    simp [re_mul,imI_mul,imJ_mul,imK_mul] at i j k
    ring_nf at i j k
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    first
      | right; left; exact ⟨sameSq (by omega),sameSq (by omega),sameSq (by omega)⟩
      | right; right; left; exact ⟨sameSq (by omega),sameSq (by omega),sameSq (by omega)⟩
      | right; right; right; right; right; exact ⟨sameSq (by omega),sameSq (by omega),sameSq (by omega)⟩

theorem cofactor_two_reorders {p : ℕ} (hp : p.Prime) (t : ℤ) (v q w : Q) (hv : v.re=0)
    (hn : t^2+normSq v=2*p) (hq : normSq q=p)
    (he : red p q*red p v=((t:ZMod p):ℍ[ZMod p])*red p q)
    (hw : q*v*star q=(p:Q)*w) : Reordered v w := by
  obtain ⟨u,hu,hr⟩ := cofactor_two hp t v q w hv hn hq he hw
  exact norm_two_order u v w hu hr

/-- Both chosen primes preserve sorted shape for all input representations.
The second triple verifies that n itself has the required narrow representation. -/
theorem obstruction_20182 :
    Squarefree (20182:ℕ) ∧ (20182:ℕ)%3=1 ∧ (20182:ℕ)%8≠7 ∧
    Nat.Prime 20183 ∧ Nat.Prime 10093 ∧
    (142:ℤ)^2+3^2+3^2=20182 ∧ 81*(20182:ℤ)<148*(142-3)^2 ∧
    (101:ℤ)^2+75^2+66^2=20182 ∧ 148*(101-66)^2≤81*(20182:ℤ) ∧
    ∀ v q w : Q, v.re=0 → normSq v=20182 →
      ((normSq q=20183 ∧
        (red 20183 q*red 20183 v=red 20183 q ∨ red 20183 q*red 20183 v= -red 20183 q) ∧
        q*v*star q=20183*w) ∨
       (normSq q=10093 ∧ (∃ t : ℤ, (t=2 ∨ t= -2) ∧
          red 10093 q*red 10093 v=((t:ZMod 10093):ℍ[ZMod 10093])*red 10093 q) ∧
          q*v*star q=10093*w)) → Reordered v w := by
  refine ⟨by decide +kernel,by decide,by decide,by norm_num,by norm_num,by decide,by decide,by decide,by decide,?_⟩
  intro v q w hv hn h
  rcases h with ⟨hq,he,hw⟩|⟨hq,⟨t,ht,he⟩,hw⟩
  · obtain ⟨hi,hj,hk⟩ := rigid_either_sign (p := 20183) (by norm_num) v q w hv (by omega) hq he hw
    simp [Reordered,hi,hj,hk]
  · exact cofactor_two_reorders (p := 10093) (by norm_num) t v q w hv
      (by rcases ht with rfl|rfl <;> rw [hn] <;> decide) hq he hw

end A395008QuaternionLift
