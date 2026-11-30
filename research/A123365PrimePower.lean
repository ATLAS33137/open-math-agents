import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a123365
/-- Exact definition from the A123365 venue statement. -/
noncomputable def cubes (k : ℕ) : ℕ := Nat.card (Set.range fun x : ZMod k => x ^ 3)
end OMA.S_oeis_a123365

namespace A123365PrimePower
open OMA.S_oeis_a123365
-- This decomposition is from merged PR #94742, L4_cubes_decomp.
theorem L4_cubes_decomp (n : ℕ) [NeZero n] : cubes n = Nat.card (Set.range fun u : (ZMod n)ˣ => u ^ 3) + Nat.card {y : ZMod n | ∃ x : ZMod n, ¬ IsUnit x ∧ x ^ 3 = y} := by
  unfold cubes
  rw [← Nat.card_image_of_injective Units.val_injective (Set.range fun u : (ZMod n)ˣ => u ^ 3)]
  have hsplit : (Set.range fun x : ZMod n => x ^ 3) =
      (Units.val '' Set.range fun u : (ZMod n)ˣ => u ^ 3) ∪
        {y : ZMod n | ∃ x : ZMod n, ¬ IsUnit x ∧ x ^ 3 = y} := by
    ext y
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : IsUnit x
      · left
        exact ⟨hx.unit ^ 3, ⟨hx.unit, rfl⟩, by simp⟩
      · right
        exact ⟨x, hx, rfl⟩
    · rintro (⟨_, ⟨u, rfl⟩, rfl⟩ | ⟨x, _, rfl⟩)
      · exact ⟨(u : ZMod n), by simp⟩
      · exact ⟨x, rfl⟩
  have hdisj : Disjoint (Units.val '' Set.range fun u : (ZMod n)ˣ => u ^ 3)
      {y : ZMod n | ∃ x : ZMod n, ¬ IsUnit x ∧ x ^ 3 = y} := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨x, hx, hxy⟩
    apply hx
    have : IsUnit (x ^ 3) := by rw [hxy]; exact Units.isUnit _
    exact (isUnit_pow_iff (by norm_num)).1 this
  simp only [Nat.card_coe_set_eq]
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

private theorem unit_count (q e : ℕ) (hq : q.Prime) (hm : q % 3=2) (he : 0<e) :
    Nat.card (Set.range fun u : (ZMod (q^e))ˣ => u^3) = q^(e-1)*(q-1) := by
  have : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have cd (t : ℕ) (ht : ¬3∣t) : t.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr ht).symm
  have cq := cd q (by omega)
  have cs := cd (q-1) (by have := hq.two_le; omega)
  have c : (Nat.card (ZMod (q^e))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow hq he]
    exact (cq.pow_left _).mul_left cs
  rw [c.pow_left_bijective.2.range_eq,Nat.card_coe_set_eq,Set.ncard_univ,Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime_pow hq he]

private theorem positive_nonunits (q e : ℕ) (hq : q.Prime) (he : 0<e) :
    0 < Nat.card {y : ZMod (q^e) | ∃ x : ZMod (q^e), ¬IsUnit x ∧ x^3=y} := by
  have : Fact (1<q^e) := ⟨one_lt_pow₀ hq.one_lt (by omega)⟩
  have : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let : Nonempty {y : ZMod (q^e) | ∃ x : ZMod (q^e), ¬IsUnit x ∧ x^3=y} :=
    ⟨⟨0,0,not_isUnit_zero,by simp⟩⟩
  exact Nat.card_pos

private theorem nonunit_cap (q d : ℕ) (hq : q.Prime) :
    Nat.card {y : ZMod (q^(d+3)) | ∃ x : ZMod (q^(d+3)), ¬IsUnit x ∧ x^3=y} ≤ q^d := by
  classical
  have : NeZero (q^(d+3)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let F := (Finset.range (q^d)).image (fun t => ((q^3*t : ℕ) : ZMod (q^(d+3))))
  have sub : {y : ZMod (q^(d+3)) | ∃ x : ZMod (q^(d+3)), ¬IsUnit x ∧ x^3=y} ⊆ (F : Set _) := by
    rintro _ ⟨x,hx,rfl⟩
    have hd : q ∣ x.val := by
      rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime] at hx
      by_contra h
      exact hx (Nat.Coprime.pow_right _ (hq.coprime_iff_not_dvd.mpr h).symm)
    obtain ⟨t,ht⟩ := hd
    apply Finset.mem_image.mpr
    refine ⟨t^3 % q^d,Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hq.pos _)),?_⟩
    rw [← ZMod.natCast_zmod_val x,ht,← Nat.cast_pow]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have h := (Nat.mod_modEq (t^3) (q^d)).mul_left' (q^3)
    simpa only [mul_pow,pow_add,mul_comm (q^d) (q^3)] using h
  simp only [Nat.card_coe_set_eq]
  calc _ ≤ (F : Set _).ncard := Set.ncard_le_ncard sub (Finset.finite_toSet _)
       _ = F.card := Set.ncard_coe_finset F
       _ ≤ (Finset.range (q^d)).card := Finset.card_image_le
       _ = q^d := Finset.card_range _

/-- For a prime q=2 mod 3 and exponent d+3, an integer p≥7 cannot solve
the mixed-prime leaf equation. For odd q the equation would trap p strictly
between 2q−2 and 2q−1. -/
theorem high_prime_power {p q d : ℕ} (hp : 7≤p) (hq : q.Prime) (hm : q%3=2) :
    (p+2)*cubes (q^(d+3)) ≠ p*q^(d+3)+2 := by
  have : NeZero (q^(d+3)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let t := Nat.card {y : ZMod (q^(d+3)) | ∃ x : ZMod (q^(d+3)), ¬IsUnit x ∧ x^3=y}
  have ht : 1 ≤ t := positive_nonunits q (d+3) hq (by omega)
  have hu : t ≤ q^d := nonunit_cap q d hq
  have hc : cubes (q^(d+3)) = q^(d+2)*(q-1)+t := by
    rw [L4_cubes_decomp,unit_count q (d+3) hq hm (by omega)]
    rfl
  intro he
  rw [hc] at he
  have qp := hq.two_le
  let A := q^d
  change t ≤ A at hu
  have Ap : 0<A := pow_pos hq.pos _
  have hb : q^(d+3) = A*q^3 := by rw [pow_add]
  have ha : q^(d+2) = A*q^2 := by rw [pow_add]
  rw [ha,hb] at he
  have hqm : q-1+1=q := by omega
  have hg : 0 < A*q^2 - t := by
    have hq2 : 2 ≤ q^2 := by nlinarith
    have hx := Nat.mul_le_mul_left A hq2
    omega
  let gap := A*q^2-t
  have hgap : gap+t=A*q^2 := by dsimp [gap]; omega
  have hid : p*gap+2=2*(A*q^2*(q-1)+t) := by nlinarith only [he,hgap,hqm,congrArg (fun z : ℕ => p*z) hgap,congrArg (fun z : ℕ => p*A*q^2*z) hqm]
  by_cases hq2 : q=2
  · subst q
    have hpg := Nat.mul_le_mul_right gap hp
    norm_num at hgap hid
    omega
  · have hlow : 2*(q-1)<p := by
      by_contra! h
      have hpg := Nat.mul_le_mul_right gap h
      have hh := congrArg (fun z : ℕ => 2*(q-1)*z) hgap
      have hh2 := Nat.mul_le_mul_right t (show 2≤q by omega)
      nlinarith only [hid,hpg,hh,hqm,hh2,ht,congrArg (fun z : ℕ => z*t) hqm]
    have hup : p<2*(q-1)+1 := by
      by_contra! h
      have hpg := Nat.mul_le_mul_right gap h
      have hh := congrArg (fun z : ℕ => (2*(q-1)+1)*z) hgap
      have hq' : 2*q+1 ≤ q^2 := by nlinarith [show 3≤q by omega]
      have hmul := Nat.mul_le_mul_right A hq'
      have ht' := Nat.mul_le_mul_left (2*q+1) hu
      nlinarith only [hid,hpg,hh,hqm,hmul,ht',congrArg (fun z : ℕ => z*t) hqm]
    omega

private theorem low_count (q e : ℕ) (hq : q.Prime) (hm : q%3=2) (he : 0<e) (hsmall : e≤2) :
    cubes (q^e)=q^(e-1)*(q-1)+1 := by
  have : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : Fact (1<q^e) := ⟨one_lt_pow₀ hq.one_lt (by omega)⟩
  rw [L4_cubes_decomp,unit_count q e hq hm he]
  congr 1
  have hs : {y : ZMod (q^e) | ∃ x : ZMod (q^e), ¬IsUnit x ∧ x^3=y} = {0} := by
    ext y; simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]; constructor
    · rintro ⟨x,hx,rfl⟩
      have hd : q ∣ x.val := by
        rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime] at hx
        by_contra h
        exact hx (Nat.Coprime.pow_right _ (hq.coprime_iff_not_dvd.mpr h).symm)
      obtain ⟨t,ht⟩ := hd
      rw [← ZMod.natCast_zmod_val x,ht,← Nat.cast_pow,ZMod.natCast_eq_zero_iff,mul_pow]
      exact (pow_dvd_pow q (show e≤3 by omega)).trans (dvd_mul_right _ _)
    · rintro rfl; exact ⟨0,not_isUnit_zero,by simp⟩
  rw [hs,Nat.card_unique]

/-- Exact venue equation, throughout the B=q^e subcase with e positive. -/
theorem prime_power {p q e : ℕ} (hp : p.Prime) (hpmod : p%3=1) (hq : q.Prime)
    (hqmod : q%3=2) (he : 0<e) : (p+2)*cubes (q^e) ≠ p*q^e+2 := by
  have p4 : p≠4 := fun h => by subst p; exact (by decide : ¬Nat.Prime 4) hp
  have p7 : 7≤p := by have := hp.two_le; omega
  by_cases small : e≤2
  · rw [low_count q e hq hqmod he small]
    have H := hq.two_le
    have hh : q-1+1=q := by omega
    rcases (show e=1 ∨ e=2 by omega) with rfl | rfl
    · simp only [Nat.sub_self,pow_zero,pow_one,one_mul,hh]; nlinarith
    · simp only [Nat.reduceSub,pow_one]
      intro eqn
      have heq : p*(q-1)=(2*q)*(q-1) := by
        have a := congrArg (fun t : ℕ => p*q*t) hh
        nlinarith only [eqn,a,congrArg (fun t : ℕ => p*t) hh]
      have pp := Nat.eq_of_mul_eq_mul_right (show 0<q-1 by omega) heq
      have hd : q ∣ p := ⟨2,by omega⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · obtain ⟨d,hd⟩ : ∃ d, e=d+3 := ⟨e-3,by omega⟩
    rw [hd]
    exact high_prime_power p7 hq hqmod

#print axioms prime_power
end A123365PrimePower
