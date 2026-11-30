import A123365TwoPrime

namespace A123365PrimeRange
open OMA.S_oeis_a123365 A123365PrimePower A123365TwoPrime

private theorem units_le (q a : ℕ) (hq : q.Prime) (hm : q%3=2) :
    q^a*(q-1) ≤ cubes (q^(a+1)) := by
  have : NeZero (q^(a+1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  rw [L4_cubes_decomp, unit_count q (a+1) hq hm (by omega)]
  simp

/-- A candidate surviving p < 2q has a bounded second prime,
uniformly in both exponents. The exponents are a+2 and b+2. -/
theorem second_prime_bound {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hd : q ≠ r) (hqm : q%3=2) (hrm : r%3=2) (hpm : p%3=1)
    (hpq : p < 2*q)
    (he : (p+2)*cubes (q^(a+2)*r^(b+2)) = p*(q^(a+2)*r^(b+2))+2) :
    r ≤ (2*q-1)*(q-1) := by
  have hcp := (Nat.coprime_primes hq hr).mpr hd
  rw [L3_cubes_mul _ _ ((hcp.pow_left _).pow_right _)] at he
  have h := Nat.mul_le_mul_left (p+2) (Nat.mul_le_mul
    (units_le q (a+1) hq hqm) (units_le r (b+1) hr hrm))
  rw [he] at h
  let k := q^(a+1)*r^(b+1)
  have hk : 2 < k := by
    dsimp [k]
    rw [pow_succ, pow_succ]
    have := hq.two_le
    have := hr.two_le
    have := Nat.one_le_pow a q (by omega)
    have := Nat.one_le_pow b r (by omega)
    nlinarith only [Nat.mul_le_mul (show 2 ≤ q^a*q by nlinarith) (show 2 ≤ r^b*r by nlinarith)]
  have hh : (p+2)*k*(q-1)*(r-1) ≤ p*k*q*r+2 := by
    dsimp [k]
    simp only [show a+2=(a+1)+1 by omega, show b+2=(b+1)+1 by omega, pow_succ] at h ⊢
    linarith only [h]
  have hq1 : 0 < q := hq.pos
  have hr1 : 0 < r := hr.pos
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq1)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr1)
  simp only [Nat.succ_sub_one] at hh ⊢
  have hp : p ≤ 2*x-1 := by omega
  have hp' : p+1 ≤ 2*x := by omega
  have hn := Nat.mul_le_mul_right (k*(x+y+1)) hp'
  by_contra! hbad
  have hh' : (2*x+1)*x + 1 ≤ y+1 := by
    simp only [show 2*(x+1)-1=2*x+1 by omega] at hbad
    omega
  have hb := Nat.mul_le_mul_left k hh'
  nlinarith only [hh, hn, hb, hk]
end A123365PrimeRange
