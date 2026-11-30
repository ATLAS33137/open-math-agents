import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

namespace A395746Study

theorem cross_dvd {n p q a r : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (hqn : q ∣ n) (he : p^a * (p^r+1) = 2*n) : q ∣ p^r+1 := by
  have hd : q ∣ p^a * (p^r+1) := he ▸ dvd_mul_of_dvd_right hqn 2
  rcases hq.dvd_mul.mp hd with h | h
  · exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)))
  · exact h

theorem odd_at_three {n q s : ℕ} (hq : q.Prime) (hne : q ≠ 3)
    (h3 : 3 ∣ n) (he : q^(n.factorization q)*(q^s+1)=2*n) : q % 3 = 2 ∧ Odd s := by
  have hd := cross_dvd (q := 3) (by decide) hq (Ne.symm hne) h3 he
  have hx : q^s % 3 = 2 := by omega
  have hq0 : ¬ 3 ∣ q := fun h => hne (((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm)
  have hq1 : q % 3 ≠ 1 := by
    intro h
    have z : q^s % 3 = 1 := by simp [Nat.pow_mod, h]
    omega
  have hq2 : q % 3 = 2 := by omega
  refine ⟨hq2, ?_⟩
  by_contra hs
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hs
  have z : q^s % 3 = 1 := by
    rw [show s = 2*k by omega, pow_mul, Nat.pow_mod (q^2) k 3]
    have hsq : q^2 % 3 = 1 := by rw [Nat.pow_mod, hq2]
    simp [hsq]
  omega

theorem other_primes_in_class_five {n q r s : ℕ} (hn : Odd n) (h3 : 3 ∣ n)
    (hq : q.Prime) (hne : q ≠ 3) (hqn : q ∣ n)
    (hpref : 3^(n.factorization 3)*(3^r+1) = 2*n)
    (hqref : q^(n.factorization q)*(q^s+1) = 2*n) :
    q % 12 = 5 ∧ Odd s := by
  have ho := odd_at_three hq hne h3 hqref
  have hr : Even r := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    have hh : 3^r % 4 = 3 := by
      rw [hk, pow_succ, pow_mul]
      have hz : (3^2)^k % 4 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have hd : 4 ∣ 3^r+1 := by omega
    have hd' : 4 ∣ 2*n := hpref ▸ dvd_mul_of_dvd_right hd _
    obtain ⟨b,hb⟩ := hn
    omega
  obtain ⟨k,hk⟩ := hr
  have hd := cross_dvd hq (by decide : Nat.Prime 3) hne hqn hpref
  let : Fact q.Prime := ⟨hq⟩
  have hz : ((3 : ZMod q)^k)^2+1 = 0 := by
    have zz := (ZMod.natCast_eq_zero_iff (3^r+1) q).2 hd
    push_cast at zz
    rwa [← pow_mul, show k*2=r by omega]
  have hc : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).2 (Ne.symm hne)
  let u := ZMod.unitOfCoprime 3 hc
  have hu := pow_card_eq_one (x := u)
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hu
  have hf := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) hu
  change ((u ^ (q - 1) : (ZMod q)ˣ) : ZMod q) = 1 at hf
  simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hf
  have hsquare : ((3 : ZMod q)^k)^2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hmod : q % 4 ≠ 3 := by
    intro hm
    obtain ⟨t,ht⟩ : ∃ t, q-1 = 2*(2*t+1) := ⟨q/4,by omega⟩
    have hpow : ((3 : ZMod q)^k)^(q-1) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hf, one_pow]
    rw [ht, pow_mul, hsquare, pow_succ, pow_mul] at hpow
    norm_num at hpow
    have htwo : (2 : ZMod q) = 0 := by
      calc
        (2 : ZMod q) = 1 + 1 := by norm_num
        _ = -1 + 1 := congrArg (fun x : ZMod q => x + 1) hpow.symm
        _ = 0 := neg_add_cancel _
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using htwo)
    have hh := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have oddq := hq.odd_of_ne_two (by rintro rfl; obtain ⟨b,hb⟩ := hn; omega)
  obtain ⟨b,hb⟩ := oddq
  have hq3 := ho.1
  exact ⟨by omega,ho.2⟩

/-- Consequence for the simultaneous divisibility hypothesis of the venue's H2. -/
theorem h2_class_constraint {n : ℕ} (hn : Odd n) (h3 : 3 ∈ n.primeFactors)
    (hall : ∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ p ^ (n.factorization p) * (p ^ r + 1) = 2 * n) :
    ∀ q ∈ n.primeFactors, q ≠ 3 → q % 12 = 5 := by
  intro q hq hne
  obtain ⟨r, _, hr⟩ := hall 3 h3
  obtain ⟨s, _, hs⟩ := hall q hq
  exact (other_primes_in_class_five hn (Nat.dvd_of_mem_primeFactors h3)
    (Nat.prime_of_mem_primeFactors hq) hne (Nat.dvd_of_mem_primeFactors hq) hr hs).1

end A395746Study
#print axioms A395746Study.h2_class_constraint
