import A123365PrimePower

namespace A123365TwoPrime
open OMA.S_oeis_a123365 A123365PrimePower

-- Multiplicativity from merged A123365 reduction #94742.
theorem L3_cubes_mul (a b : ℕ) (h : a.Coprime b) : cubes (a * b) = cubes a * cubes b := by
  unfold cubes
  set e := ZMod.chineseRemainder h
  rw [← Nat.card_image_of_injective e.injective]
  have hcomp : ((⇑e) ∘ fun x : ZMod (a * b) => x ^ 3) =
      (Prod.map (fun x : ZMod a => x ^ 3) (fun x : ZMod b => x ^ 3)) ∘ e := by
    funext x
    simp [map_pow, Prod.pow_def]
    rfl
  have himg : (e '' Set.range fun x : ZMod (a * b) => x ^ 3) =
      (Set.range fun x : ZMod a => x ^ 3) ×ˢ (Set.range fun x : ZMod b => x ^ 3) := by
    rw [← Set.range_comp, ← Set.range_prodMap, hcomp, e.surjective.range_comp]
  rw [himg, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

/-- Multiplication by q³ is an injection from residues modulo qᵈ. Its
image on cubes is exactly the set of nonunit cubes modulo q^(d+3). -/
theorem recurrence {q d : ℕ} (hq : q.Prime) (hm : q%3=2) :
    cubes (q^(d+3)) = q^(d+2)*(q-1)+cubes (q^d) := by
  classical
  have : NeZero (q^d) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero (q^(d+3)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let F (y : ZMod (q^d)) : ZMod (q^(d+3)) := ((q^3*y.val : ℕ) : ZMod (q^(d+3)))
  have bounded (y : ZMod (q^d)) : q^3*y.val < q^(d+3) := by
    rw [pow_add,mul_comm (q^d) (q^3)]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) (pow_pos hq.pos _)
  have inj : Function.Injective F := by
    intro x y he
    have hn := congrArg ZMod.val he
    change ((q^3*x.val : ℕ) : ZMod (q^(d+3))).val = ((q^3*y.val : ℕ) : ZMod (q^(d+3))).val at hn
    rw [ZMod.val_natCast_of_lt (bounded x),ZMod.val_natCast_of_lt (bounded y)] at hn
    have hh := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 3) hn
    exact ZMod.val_injective _ hh
  have mulcube (t : ℕ) : F ((t : ZMod (q^d))^3) = ((q*t : ℕ) : ZMod (q^(d+3)))^3 := by
    unfold F
    rw [← Nat.cast_pow,← Nat.cast_pow,ZMod.val_natCast]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have h := (Nat.mod_modEq (t^3) (q^d)).mul_left' (q^3)
    simpa only [mul_pow,pow_add,mul_comm (q^d) (q^3)] using h
  have im : {y : ZMod (q^(d+3)) | ∃ x : ZMod (q^(d+3)), ¬IsUnit x ∧ x^3=y} =
      F '' (Set.range fun x : ZMod (q^d) => x^3) := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩
      have hd : q∣x.val := by
        rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime] at hx
        by_contra h
        exact hx (Nat.Coprime.pow_right _ (hq.coprime_iff_not_dvd.mpr h).symm)
      obtain ⟨t,ht⟩ := hd
      exact ⟨_,⟨(t:ZMod (q^d)),rfl⟩, by rw [mulcube,←ht,ZMod.natCast_zmod_val]⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨((q*x.val : ℕ):ZMod (q^(d+3))),?_,?_⟩
      · rw [ZMod.isUnit_iff_coprime]
        exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt (dvd_mul_right ..) (dvd_pow_self q (by omega))
      · simpa only [ZMod.natCast_zmod_val] using (mulcube x.val).symm
  rw [L4_cubes_decomp,unit_count q (d+3) hq hm (by omega),im,Nat.card_image_of_injective inj]
  rfl

theorem cubes_one : cubes 1 = 1 := by
  unfold cubes
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨0,0,by simp⟩,fun y => Subsingleton.elim _ _⟩

/-- The correction term cycles with the exponent modulo three. -/
def correction (q e : ℕ) := if e%3=0 then q+1 else if e%3=1 then q^2+q else q^2+1

theorem closed_count (q e : ℕ) (hq : q.Prime) (hm : q%3=2) :
    (q^2+q+1)*cubes (q^e) = q^2*q^e+correction q e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    have qm : q-1+1=q := by have := hq.two_le; omega
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ 3≤e by omega) with rfl | rfl | rfl | he
    · simp [cubes_one,correction]; ring
    · rw [low_count q 1 hq hm (by decide) (by decide)]
      simp [correction,qm]; ring
    · rw [low_count q 2 hq hm (by decide) (by decide)]
      simp [correction]
      obtain ⟨k,hk⟩ : ∃ k,q=k+1 := ⟨q-1,by omega⟩
      rw [hk]; simp; ring
    · let d := e-3
      have hd : e=d+3 := by dsimp [d]; omega
      have H := ih d (by omega)
      rw [hd,recurrence hq hm]
      have c : correction q (d+3)=correction q d := by simp [correction]
      rw [c,Nat.mul_add,H,pow_add,pow_add]
      have hh := congrArg (fun x : ℕ => q^d*q^2*x) (show (q^2+q+1)*(q-1)+1=q^3 by
        obtain ⟨k,hk⟩ : ∃ k,q=k+1 := ⟨q-1,by omega⟩
        rw [hk]; simp; ring)
      nlinarith only [hh]

#print axioms closed_count
end A123365TwoPrime

namespace A123365TwoPrime
open OMA.S_oeis_a123365 A123365PrimePower

private theorem density_lower {r b t : ℕ} (hr : r.Prime) (hm : r%3=2)
    (hb : 0<b) (ht : 1≤t) (htr : t≤r) : (t-1)*r^b ≤ t*cubes (r^b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  let : NeZero (r^(k+1)) := ⟨pow_ne_zero _ hr.ne_zero⟩
  rw [L4_cubes_decomp,unit_count r (k+1) hr hm (by omega),Nat.add_sub_cancel,pow_succ]
  have h : (t-1)*r ≤ t*(r-1) := by
    have ht' : t-1+1=t := by omega
    have hr' : r-1+1=r := by omega
    nlinarith only [htr,congrArg (fun x => x*r) ht',congrArg (fun x => t*x) hr']
  nlinarith only [Nat.mul_le_mul_left (r^k) h]

private theorem corr_cap (q e : ℕ) (hq : 1≤q) : correction q e ≤ q^2+q := by
  have h : 0<q^2 := pow_pos hq 2
  unfold correction
  split
  · omega
  · split <;> omega

theorem five_seven {r a b : ℕ} (hr : r.Prime) (hm : r%3=2)
    (h5 : 5<r) (ha : 2≤a) (hb : 2≤b) :
    9*cubes (5^a*r^b) ≠ 7*(5^a*r^b)+2 := by
  have cop : Nat.Coprime 5 r := (Nat.coprime_primes (by decide) hr).mpr (by omega)
  rw [L3_cubes_mul _ _ ((cop.pow_left a).pow_right b)]
  intro eq
  have f := closed_count 5 a (by decide) (by decide)
  have fc := corr_cap 5 a (by decide)
  have F := Nat.pow_le_pow_right (by decide : 0<5) ha
  norm_num at f fc F
  have l5 : 25*5^a ≤ 31*cubes (5^a) := by omega
  by_cases big : 29≤r
  · have lr := density_lower hr hm (by omega : 0<b) (by decide : 1≤29) big
    have R := Nat.pow_le_pow_right (by omega : 0<r) hb
    have R' : 29^2≤r^2 := Nat.pow_le_pow_left big 2
    have M := Nat.mul_le_mul l5 lr
    have N := Nat.mul_le_mul F (R'.trans R)
    norm_num at M N
    nlinarith only [M,N,eq]
  have odd := hr.eq_two_or_odd
  have rr : r=11 ∨ r=17 ∨ r=23 := by omega
  have u5 : 25*cubes (5^a) ≤ 21*5^a := by
    by_cases h : a=2
    · subst a
      norm_num [correction] at f ⊢
      omega
    · have A := Nat.pow_le_pow_right (by decide : 0<5) (show 3≤a by omega)
      norm_num at A
      omega
  rcases rr with rfl | rr
  · have h := closed_count 11 b (by decide) (by decide)
    have c := corr_cap 11 b (by decide)
    have R := Nat.pow_le_pow_right (by decide : 0<11) hb
    norm_num at h c R
    have u : 100*cubes (11^b) ≤ 92*11^b := by omega
    have M := Nat.mul_le_mul u5 u
    nlinarith only [M,eq]
  have rb : 17≤r := by omega
  by_cases two : a=2
  · subst a
    have lr := density_lower hr hm (by omega : 0<b) (by decide : 1≤17) rb
    have R := Nat.pow_le_pow_right (by omega : 0<r) hb
    have R' : 17^2≤r^2 := Nat.pow_le_pow_left rb 2
    rw [low_count 5 2 (by decide) (by decide) (by decide) (by decide)] at eq
    norm_num at eq lr R'
    omega
  have strong5 : 125*cubes (5^a) ≤ 101*5^a := by
    by_cases three : a=3
    · subst a
      norm_num [correction] at f ⊢
      omega
    · have biga : 4≤a := by omega
      have A := Nat.pow_le_pow_right (by decide : 0<5) biga
      norm_num at A
      omega
  have u : 1000*cubes (r^b) ≤ 959*r^b := by
    have R := Nat.pow_le_pow_right (by omega : 0<r) hb
    have h := closed_count r b hr hm
    have c := corr_cap r b (by omega)
    rcases rr with rfl | rfl <;> norm_num at h c R <;> omega
  have M := Nat.mul_le_mul strong5 u
  nlinarith only [M,eq]

#print axioms five_seven
end A123365TwoPrime

namespace A123365TwoPrime
open OMA.S_oeis_a123365

/-- In a two-prime solution neither odd prime can have exponent 1 modulo 3. -/
theorem exponent_obstruction {q r a b p : ℕ} (hq : q.Prime) (hm : q%3=2)
    (hodd : 2<q) (hcop : q.Coprime r) (ha : a%3=1) :
    (p+2)*cubes (q^a*r^b) ≠ p*(q^a*r^b)+2 := by
  intro h
  have f := closed_count q a hq hm
  have hmod := congrArg (fun n : ℕ => n%q) f
  simp [correction,ha,Nat.add_mod,Nat.mul_mod,pow_succ] at hmod
  have dv : q ∣ cubes (q^a) := Nat.dvd_of_mod_eq_zero (by simpa [Nat.mod_eq_of_lt hq.one_lt] using hmod)
  have dvB : q ∣ q^a*r^b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a≠0)) _
  rw [L3_cubes_mul _ _ ((hcop.pow_left a).pow_right b)] at h
  have d : q ∣ p*(q^a*r^b)+2 := h ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dv _) _
  have e : q ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dvB p)).mpr d
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hodd) e

#print axioms exponent_obstruction
end A123365TwoPrime
