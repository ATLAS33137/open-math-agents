import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option backward.isDefEq.respectTransparency false
namespace A395008QuaternionLift
open Quaternion
abbrev Q := ℍ[ℤ]
def red (p : ℕ) (q : Q) : ℍ[ZMod p] := ⟨q.re,q.imI,q.imJ,q.imK⟩
@[simp] theorem red_mul (p : ℕ) (a b : Q) : red p (a*b)=red p a*red p b := by
  ext <;> simp [red,re_mul,imI_mul,imJ_mul,imK_mul]
@[simp] theorem red_sub (p : ℕ) (a b : Q) : red p (a-b)=red p a-red p b := by
  ext <;> simp [red]
@[simp] theorem red_star (p : ℕ) (a : Q) : red p (star a)=star (red p a) := by
  ext <;> simp [red]
@[simp] theorem red_scalar (p : ℕ) (s : ℤ) : red p (s : Q)=((s : ZMod p) : ℍ[ZMod p]) := by
  ext <;> simp [red]
theorem norm_red (p : ℕ) (a : Q) : ((normSq a : ℤ) : ZMod p)=normSq (red p a) := by
  rw [normSq_def',normSq_def']; simp [red]
def ScalarDiv (k : ℤ) (a : Q) := ∃ b : Q, a = (k : Q)*b
theorem div_of_red {k : ℕ} {a : Q} (h : red k a=0) : ScalarDiv (k : ℤ) a := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.re k).mp (congrArg QuaternionAlgebra.re h)
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.imI k).mp (congrArg QuaternionAlgebra.imI h)
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.imJ k).mp (congrArg QuaternionAlgebra.imJ h)
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.imK k).mp (congrArg QuaternionAlgebra.imK h)
  exact ⟨⟨t,u,v,w⟩,by ext <;> simpa [re_mul,imI_mul,imJ_mul,imK_mul]⟩

/-- Conjugation by an eigenquaternion of norm p has integral coefficients on v. -/
theorem integral_conjugate {p : ℕ} (hp : p.Prime) {q v : Q}
    (hq : normSq q=(p : ℤ)) (he : red p q * red p v=red p q) :
    ∃ w : Q, q*v*star q=(p : Q)*w ∧ normSq w=normSq v ∧ w.re=v.re := by
  have hz : red p (q*v*star q)=0 := by
    rw [red_mul,red_mul,he,← red_mul,self_mul_star,hq]
    change red p ((p : ℤ) : Q)=0
    rw [red_scalar]
    simp
  obtain ⟨w,hw⟩ := div_of_red hz
  have hw' : q*v*star q=(p : Q)*w := by simpa using hw
  have normEq := congrArg (fun a : Q => normSq a) hw'
  simp only [map_mul,normSq_star,hq,normSq_natCast] at normEq
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have nn : normSq w=normSq v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination -normEq
  have r := congrArg QuaternionAlgebra.re hw'
  have realId : (q*v*star q).re = normSq q * v.re := by
    simp [re_mul,imI_mul,imJ_mul,imK_mul,normSq_def']; ring
  rw [realId,hq] at r
  simp only [Quaternion.re_mul,Quaternion.re_natCast,Quaternion.imI_natCast,Quaternion.imJ_natCast,Quaternion.imK_natCast,zero_mul,sub_zero] at r
  exact ⟨w,hw',nn,(mul_left_cancel₀ hp0 r).symm⟩

/-- An integral norm-p factor obtained from a short vector in the same congruence class. -/
theorem reduce_short_factor {p k : ℕ} (hp : p.Prime) (hk0 : 0<k) (hk : k<p)
    {q r v : Q} (hn : normSq q = k*p) (hr : normSq r=k) (hc : red k r=red k q)
    (he : red p q * red p v=red p q) :
    ∃ t : Q, normSq t=p ∧ red p t * red p v=red p t := by
  have hz : red k (star r*q)=0 := by
    rw [red_mul,red_star,←hc,star_mul_self,←norm_red,hr]
    simp
  obtain ⟨t,ht⟩ := div_of_red hz
  have hkn : (k : ℤ)≠0 := by exact_mod_cast hk0.ne'
  have normEq := congrArg (fun a : Q => normSq a) ht
  simp only [map_mul,normSq_star,hr,hn,normSq_intCast] at normEq
  have htN : normSq t=p := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hkn)
    linear_combination -normEq
  refine ⟨t,htN,?_⟩
  let : Fact p.Prime := ⟨hp⟩
  have hkF : (k : ZMod p)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hk0 hk) ((ZMod.natCast_eq_zero_iff k p).1 h)
  have htr := congrArg (red p) ht
  rw [red_mul,red_mul,red_scalar] at htr
  push_cast at htr
  have he' := congrArg (fun x : ℍ[ZMod p] => red p (star r)*x) he
  simp only [←mul_assoc,htr] at he'
  rw [←Quaternion.coe_natCast] at he'
  calc
    red p t * red p v = (((k:ZMod p)⁻¹ : ZMod p) : ℍ[ZMod p]) *
        (((k:ZMod p) : ℍ[ZMod p]) * red p t * red p v) := by
          rw [←mul_assoc,←mul_assoc,←Quaternion.coe_mul,inv_mul_cancel₀ hkF]; simp
    _ = red p t := by
        rw [he',←mul_assoc,←Quaternion.coe_mul,inv_mul_cancel₀ hkF]; simp

private def residue (k : ℕ) (q : Q) : Q :=
  ⟨q.re.bmod k,q.imI.bmod k,q.imJ.bmod k,q.imK.bmod k⟩
private theorem residue_red (k : ℕ) (q : Q) : red k (residue k q)=red k q := by
  have ar (a : ℤ) : ((a.bmod k : ℤ) : ZMod k)=(a : ZMod k) := by
    rw [Int.bmod_eq_self_sub_mul_bdiv]; push_cast; simp
  ext <;> apply ar
private theorem residue_bound {k : ℕ} (hk : k=2 ∨ k=3) (q : Q) :
    normSq (residue k q) ≤ 4 := by
  have bd (a : ℤ) : (a.bmod k)^2≤1 := by
    have hi := Int.bmod_le (x := a) (m := k) (by omega)
    have lo := Int.le_bmod (x := a) (m := k) (by omega)
    have : a.bmod k = -1 ∨ a.bmod k = 0 ∨ a.bmod k=1 := by rcases hk with rfl|rfl <;> omega
    rcases this with h|h|h <;> rw [h] <;> decide
  change normSq _ ≤ _
  rw [normSq_def']; dsimp [residue]; linarith [bd q.re,bd q.imI,bd q.imJ,bd q.imK]
private theorem two_residue_norm (q : Q) : 4 ∣ normSq q-normSq (residue 2 q) := by
  have ar (a : ℤ) : 4 ∣ a^2-(a.bmod 2)^2 :=
    ⟨a*(a.bdiv 2)-(a.bdiv 2)^2,by rw [Int.bmod_eq_self_sub_mul_bdiv]; push_cast; ring⟩
  obtain ⟨a,ha⟩ := ar q.re
  obtain ⟨b,hb⟩ := ar q.imI
  obtain ⟨c,hc⟩ := ar q.imJ
  obtain ⟨d,hd⟩ := ar q.imK
  refine ⟨a+b+c+d,?_⟩
  simp only [normSq_def',residue]; linear_combination ha+hb+hc+hd

theorem eigen_of_short {p k : ℕ} (hp : p.Prime) (hpl : 3<p) (hk : k=1 ∨ k=2 ∨ k=3)
    {q v : Q} (hn : normSq q=k*p) (he : red p q * red p v=red p q) :
    ∃ t : Q, normSq t=p ∧ red p t * red p v=red p t := by
  rcases hk with rfl|hk
  · exact ⟨q,by simpa using hn,he⟩
  let r := residue k q
  have hc : red k r=red k q := residue_red k q
  have hbd : normSq r≤4 := residue_bound hk q
  have hd : (k:ℤ) ∣ normSq r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
    rw [norm_red,hc,←norm_red,hn]; push_cast; simp
  have hpos : 0<normSq r := by
    by_contra! hz
    have hzero : r=0 := Quaternion.normSq_eq_zero.mp (le_antisymm hz (Quaternion.normSq_nonneg))
    have hqz : red k q=0 := by rw [←hc,hzero]; ext <;> simp [red]
    obtain ⟨t,ht⟩ := div_of_red hqz
    have nn := congrArg (fun a : Q => normSq a) ht
    simp only [hn,map_mul,normSq_intCast] at nn
    have kn : (k:ℤ) ≠0 := by rcases hk with rfl|rfl <;> decide
    have pp : (p:ℤ)=(k:ℤ)*normSq t := by apply mul_left_cancel₀ kn; linear_combination nn
    have hdiv : k∣p := by exact_mod_cast (show (k:ℤ) ∣ (p:ℤ) from ⟨_,pp⟩)
    rcases (Nat.dvd_prime hp).1 hdiv with h|h <;> omega
  have hr : normSq r=k := by
    rcases hk with rfl|rfl
    · have h := two_residue_norm q
      change 4 ∣ normSq q - normSq r at h
      rw [hn] at h
      have := hp.eq_two_or_odd
      omega
    · omega
  exact reduce_short_factor hp (by omega) (by omega) hn hr hc he

end A395008QuaternionLift
