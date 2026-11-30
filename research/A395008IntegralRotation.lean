import A395008LiftExistence
import A395008SplitPrime
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime

set_option backward.isDefEq.respectTransparency false
namespace A395008QuaternionLift
open Quaternion

/-- A common denominator works for all input representations at this radius. -/
theorem common_integral_lift {n : ℕ} (hl : 3<n) (he : n%8≠7) (hm : n%3=1) :
    ∃ p : ℕ, p.Prime ∧ 3<p ∧ p ∣ n+1 ∧ ∀ v : Q, v.re=0 → normSq v=n →
      ∃ q w : Q, normSq q=p ∧ red p q*red p v=red p q ∧
        q*v*star q=(p:Q)*w ∧ w.re=0 ∧ normSq w=n := by
  obtain ⟨p,hp,h2,h3,hd⟩ := A395008SplitPrime.split_prime hl he hm
  have hpl : 3<p := by have := hp.two_le; omega
  refine ⟨p,hp,hpl,hd,?_⟩
  intro v hv hn
  obtain ⟨q,hq,hE⟩ := eigen_exists hp hpl v hv (by simpa [hn] using hd)
  obtain ⟨w,hw,hwN,hwR⟩ := integral_conjugate hp hq hE
  exact ⟨q,w,hq,hE,hw,hwR.trans hv,hwN.trans hn⟩

def Shape (v w : Q) : Prop := v.imI^2=w.imI^2 ∧ v.imJ^2=w.imJ^2 ∧ v.imK^2=w.imK^2

private theorem unit_shape (u v : Q) (hu : normSq u=1) : Shape (u*v*star u) v := by
  obtain ⟨a,b,c,d⟩ := u
  rw [normSq_def'] at hu
  change a^2+b^2+c^2+d^2=1 at hu
  have ar (z : ℤ) (h : z^2 ≤ 1) : z= -1 ∨ z=0 ∨ z=1 := by
    have hl : -1≤z := by by_contra! hl; nlinarith [mul_nonneg (show 0≤-z-2 by omega) (show 0≤-z+2 by omega)]
    have hh : z≤1 := by by_contra! hh; nlinarith [mul_nonneg (show 0≤z-2 by omega) (show 0≤z+2 by omega)]
    omega
  have ha := ar a (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d])
  have hb := ar b (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d])
  have hc := ar c (by nlinarith [sq_nonneg b,sq_nonneg a,sq_nonneg d])
  have hd := ar d (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg a])
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> norm_num at hu
  all_goals simp [Shape,re_mul,imI_mul,imJ_mul,imK_mul]

/-- When p=n+1, this entire family of integral rotations preserves every
coordinate magnitude. It cannot improve a wide representation. -/
theorem rigid_at_successor {p : ℕ} (hp : p.Prime) (v q w : Q)
    (hv : v.re=0) (hn : normSq v+1=p) (hq : normSq q=p)
    (he : red p q * red p v=red p q) (hw : q*v*star q=(p:Q)*w) : Shape w v := by
  have rp1 : red p 1=1 := by ext <;> simp [red]
  have hz : red p (q*(1-v))=0 := by rw [red_mul,red_sub,rp1,mul_sub,mul_one,he,sub_self]
  obtain ⟨u,hu⟩ := div_of_red hz
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have hq0 : (p:Q)≠0 := by intro e; exact hp0 (by simpa using congrArg QuaternionAlgebra.re e)
  have hstar : star (1+v)=1-v := by ext <;> simp [hv]
  have hN : normSq (1+v)=(p:ℤ) := by
    simp [normSq_def',hv] at hn ⊢
    linarith
  have hNm : normSq (1-v)=(p:ℤ) := by rw [←hstar,normSq_star,hN]
  have nn := congrArg (fun a : Q => normSq a) hu
  simp only [map_mul,hq,hNm,normSq_intCast] at nn
  have hU : normSq u=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination -nn
  have hprov : (1-v)*(1+v)=(p:Q) := by rw [←hstar,star_mul_self,hN]; rfl
  have e := congrArg (fun t : Q => t*(1+v)) hu
  change q*(1-v)*(1+v)=((p:ℤ):Q)*u*(1+v) at e
  rw [mul_assoc,hprov,mul_assoc] at e
  have qs : q=u*(1+v) := by
    apply mul_left_cancel₀ hq0
    simpa [Nat.cast_comm] using e
  have uw : w=u*v*star u := by
    apply mul_left_cancel₀ hq0
    rw [←hw,qs,star_mul]
    calc
      u*(1+v)*v*(star (1+v)*star u) = u*v*((1+v)*star (1+v))*star u := by noncomm_ring
      _ = (p:Q)*(u*v*star u) := by
        rw [self_mul_star,hN]
        change u*v*(p:Q)*star u=(p:Q)*(u*v*star u)
        rw [←mul_assoc (p:Q) (u*v) (star u),Nat.cast_comm p (u*v)]
  rw [uw]
  exact unit_shape u v hU

/-- The same rigidity holds for either sign of the modular eigenvalue. -/
theorem rigid_either_sign {p : ℕ} (hp : p.Prime) (v q w : Q)
    (hv : v.re=0) (hn : normSq v+1=p) (hq : normSq q=p)
    (he : red p q * red p v=red p q ∨ red p q * red p v= -red p q)
    (hw : q*v*star q=(p:Q)*w) : Shape w v := by
  rcases he with he|he
  · exact rigid_at_successor hp v q w hv hn hq he hw
  have hr : red p (-v)= -red p v := by ext <;> simp [red]
  have H := rigid_at_successor hp (-v) q (-w) (by simp [hv]) (by simpa using hn) hq
    (by rw [hr,mul_neg,he,neg_neg]) (by simpa using congrArg Neg.neg hw)
  simpa [Shape] using H

/-- A concrete radius above 20000 where the lift turns a wide triple into a narrow one. -/
theorem improvement_20059 :
    let v : Q := ⟨0,141,13,-3⟩
    let q : Q := ⟨2,0,0,-1⟩
    let w : Q := ⟨0,95,-105,-3⟩
    Squarefree (20059:ℕ) ∧ (20059:ℕ)%3=1 ∧ (20059:ℕ)%8≠7 ∧
    normSq v=20059 ∧ normSq q=5 ∧ red 5 q * red 5 v=red 5 q ∧
    q*v*star q=5*w ∧ normSq w=20059 ∧
    81*(20059:ℤ)<148*(141-3)^2 ∧ 148*(105-3)^2≤81*(20059:ℤ) := by
  dsimp only
  refine ⟨by decide +kernel,by decide,by decide,by decide,by decide,?_,?_,by decide,by decide,by decide⟩
  · ext <;> decide
  · ext <;> decide

/-- At this eligible radius the only prime dividing n+1 cannot improve the
displayed wide representation via the eigenquaternion lift. -/
theorem obstruction_20146 :
    let v : Q := ⟨0,141,16,3⟩
    Squarefree (20146:ℕ) ∧ (20146:ℕ)%3=1 ∧ (20146:ℕ)%8≠7 ∧
    Nat.Prime 20147 ∧ normSq v=20146 ∧ 81*(20146:ℤ)<148*(141-3)^2 ∧
    ∀ q w : Q, normSq q=20147 → (red 20147 q * red 20147 v=red 20147 q ∨
      red 20147 q * red 20147 v= -red 20147 q) →
      q*v*star q=20147*w → Shape w v := by
  dsimp only
  refine ⟨by decide +kernel,by decide,by decide,by norm_num,by decide,by decide,?_⟩
  intro q w hq he hw
  exact rigid_either_sign (p := 20147) (by norm_num) _ _ _ rfl (by decide) hq he hw

end A395008QuaternionLift
