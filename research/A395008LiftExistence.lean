import A395008QuaternionLift
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NoncommRing

set_option backward.isDefEq.respectTransparency false
namespace A395008QuaternionLift
open Quaternion
private theorem projection {F : Type*} [Field F] (h2 : (2:F)≠0)
    (v : ℍ[F]) (hv : v.re=0) (hn : normSq v= -1) :
    ∃ g : ℍ[F] → F, (∀ a b, g (a-b)=g a-g b) ∧
      ∀ t : ℍ[F], t*v= -t → t.re=0 → g t=0 → t=0 := by
  have hn' := hn
  rw [normSq_def',hv] at hn'
  have which : 1+v.imI^2≠0 ∨ 1+v.imJ^2≠0 ∨ 1+v.imK^2≠0 := by
    by_contra! h
    exact h2 (by linear_combination h.1+h.2.1+h.2.2-hn')
  have sol (a b x : F) (hx : 1+x^2≠0) (h : a+b*x=0) (hh : b-a*x=0) : a=0 ∧ b=0 := by
    have ha := (mul_eq_zero.mp (show a*(1+x^2)=0 by linear_combination h-x*hh)).resolve_right hx
    exact ⟨ha,by simpa [ha] using hh⟩
  rcases which with hi|hj|hk
  · refine ⟨QuaternionAlgebra.imI,fun _ _ => rfl,?_⟩
    intro t ht htr hti
    have j := congrArg QuaternionAlgebra.imJ ht
    have k := congrArg QuaternionAlgebra.imK ht
    simp [imJ_mul,imK_mul,hv,htr,hti] at j k
    obtain ⟨hj,hk⟩ := sol t.imJ t.imK v.imI hi (by linear_combination j) (by linear_combination -k)
    ext <;> simp [htr,hti,hj,hk]
  · refine ⟨QuaternionAlgebra.imJ,fun _ _ => rfl,?_⟩
    intro t ht htr htj
    have i := congrArg QuaternionAlgebra.imI ht
    have k := congrArg QuaternionAlgebra.imK ht
    simp [imI_mul,imK_mul,hv,htr,htj] at i k
    obtain ⟨hk,hi⟩ := sol t.imK t.imI v.imJ hj (by linear_combination k) (by linear_combination -i)
    ext <;> simp [htr,htj,hi,hk]
  · refine ⟨QuaternionAlgebra.imK,fun _ _ => rfl,?_⟩
    intro t ht htr htk
    have i := congrArg QuaternionAlgebra.imI ht
    have j := congrArg QuaternionAlgebra.imJ ht
    simp [imI_mul,imJ_mul,hv,htr,htk] at i j
    obtain ⟨hi,hj⟩ := sol t.imI t.imJ v.imK hk (by linear_combination i) (by linear_combination -j)
    ext <;> simp [htr,htk,hi,hj]

private abbrev Box (d : ℕ) := Fin (d+1) × Fin (d+1) × Fin (d+1) × Fin (d+1)
private def point {d : ℕ} (a : Box d) : Q := ⟨a.1.val,a.2.1.val,a.2.2.1.val,a.2.2.2.val⟩
private theorem norm_bound {d : ℕ} (a b : Box d) :
    normSq (point a-point b)≤4*(d:ℤ)^2 := by
  have ar (i j : Fin (d+1)) : ((i.val:ℤ)-j.val)^2≤(d:ℤ)^2 := by
    have hi := i.isLt; have hj := j.isLt
    nlinarith [mul_nonneg (show 0≤(d:ℤ)-(i.val-j.val) by omega)
      (show 0≤(d:ℤ)+(i.val-j.val) by omega)]
  simp [normSq_def',point]
  linarith [ar a.1 b.1,ar a.2.1 b.2.1,ar a.2.2.1 b.2.2.1,ar a.2.2.2 b.2.2.2]
private theorem point_inj {d : ℕ} : Function.Injective (@point d) := by
  rintro ⟨a,b,c,e⟩ ⟨f,g,h,i⟩ he
  have ha := congrArg QuaternionAlgebra.re he
  have hb := congrArg QuaternionAlgebra.imI he
  have hc := congrArg QuaternionAlgebra.imJ he
  have hd := congrArg QuaternionAlgebra.imK he
  simp [point] at ha hb hc hd
  simp only [Prod.mk.injEq]
  exact ⟨Fin.ext ha,Fin.ext hb,Fin.ext hc,Fin.ext hd⟩

/-- Every odd p>3 dividing n+1 yields an integral quaternion rotation, for
every particular pure vector representing n. -/
theorem eigen_exists {p : ℕ} (hp : p.Prime) (hpl : 3<p)
    (v : Q) (hv : v.re=0) (hn : p ∣ (normSq v).toNat+1) :
    ∃ q : Q, normSq q=p ∧ red p q * red p v=red p q := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p)≠0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h))
  let V := red p v
  have hv0 : V.re=0 := by simp [V,red,hv]
  have hn0 : normSq V= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hn
    rw [Nat.cast_add,Nat.cast_one,←Int.cast_natCast,Int.toNat_of_nonneg normSq_nonneg,norm_red] at h
    linear_combination h
  have vsq : V*V=1 := by
    have hs : star V= -V := by ext <;> simp [hv0]
    have e := V.self_mul_star
    rw [hs,hn0] at e
    simpa using congrArg Neg.neg e
  obtain ⟨g,gs,gk⟩ := projection h2 V hv0 hn0
  let d := p.sqrt
  let T (a : Box d) := red p (point a)*V-red p (point a)
  let key (a : Box d) := ((T a).re,g (T a))
  have hcard : Fintype.card (ZMod p × ZMod p) < Fintype.card (Box d) := by
    simp [Box,Fintype.card_prod,ZMod.card]
    have h := Nat.lt_succ_sqrt p
    dsimp [d]
    nlinarith [Nat.mul_self_lt_mul_self h]
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard
  have he0 := congrArg Prod.fst heq
  have he1 := congrArg Prod.snd heq
  have htv (j : Box d) : T j*V= -(T j) := by
    dsimp [T]; rw [sub_mul,mul_assoc,vsq,mul_one]; abel
  have hzero : T a-T b=0 :=
    gk _ (by rw [sub_mul,htv,htv]; abel) (by simpa [key] using sub_eq_zero.mpr he0)
      (by rw [gs]; exact sub_eq_zero.mpr he1)
  let q := point a-point b
  have hnz : q≠0 := fun h => hab (point_inj (sub_eq_zero.mp h))
  have hev : red p q*V=red p q := by
    change red p (point a-point b)*V=red p (point a-point b)
    rw [red_sub,sub_mul]
    dsimp [T] at hzero
    apply sub_eq_zero.mp
    linear_combination (norm := abel) hzero
  have hdv : (p:ℤ) ∣ normSq q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [norm_red]
    have e := congrArg (fun a : ℍ[ZMod p] => normSq a) hev
    simp only [map_mul,hn0,mul_neg,mul_one] at e
    exact (mul_eq_zero.mp (show 2*normSq (red p q)=0 by linear_combination -e)).resolve_left h2
  have hdlt : d^2<p := by
    have h := Nat.sqrt_le' p
    have notsq : ¬IsSquare p := hp.not_isSquare
    exact lt_of_le_of_ne h (fun e => notsq ⟨d,by simpa [sq] using e.symm⟩)
  obtain ⟨c,hc⟩ := hdv
  have npos : 0<normSq q := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hnz))
  have nbound := norm_bound a b
  change normSq q≤_ at nbound
  have hdi : (d:ℤ)^2 < p := by exact_mod_cast hdlt
  have ppos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have cpos : 0<c := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ppos.le h]
  have csmall : c<4 := by by_contra! h; nlinarith [mul_nonneg ppos.le (show 0≤c-4 by omega)]
  apply eigen_of_short hp hpl (k := c.toNat) (by omega) (q := q) (v := v) _ hev
  rw [Int.toNat_of_nonneg cpos.le,hc,mul_comm]

end A395008QuaternionLift
