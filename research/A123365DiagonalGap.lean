import A123365TwoPrime

namespace A123365DiagonalGap
open OMA.S_oeis_a123365 A123365PrimePower A123365TwoPrime

private theorem gap_int (m t p : ℤ) (hm : 17 ≤ m) (ht : t^2 ≤ 2*m)
    (hp : p%6=1) (hmod : m%6=5)
    (h : (p+2)*(((m-t)^2-(m-t)+1)*((m+t)^2-(m+t)+1)) =
      p*((m-t)^2*(m+t)^2)+2) : False := by
  let D := (2*m+1)*(m^2-t^2)-4*m^2+2*m-1
  have eq : (p-m)*D =
    -m*(m-1)*(m-3) - t^2*(2*m^2-5*m-2-2*t^2) := by
    dsimp [D]
    linarith only [h]
  have dpos : 0 < D := by
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ 2*m+1 by omega) (show 0 ≤ 2*m-t^2 by omega),
      mul_nonneg (show 0 ≤ m^2 by positivity) (show 0 ≤ m-10 by omega), sq_nonneg m]
  have coef : 0 ≤ 2*m^2-5*m-2-2*t^2 := by nlinarith [sq_nonneg (m-10)]
  have neg : p < m := by
    by_contra! hn
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hn) dpos.le,
      mul_pos (mul_pos (show 0<m by omega) (show 0<m-1 by omega)) (show 0<m-3 by omega),
      mul_nonneg (sq_nonneg t) coef]
  have small : p ≤ m-4 := by omega
  have pos : 0 < (p-m+4)*D := by
    have h1 := mul_nonneg (show 0 ≤ 2*m^2+3*m+2 by positivity) (sub_nonneg.mpr ht)
    have h2 := mul_nonneg (sq_nonneg m) (show 0 ≤ 3*m-15 by omega)
    dsimp [D] at eq ⊢
    nlinarith only [eq,h1,h2,sq_nonneg (t^2),sq_nonneg m,hm]
  nlinarith only [pos,mul_nonpos_of_nonpos_of_nonneg (show p-m+4 ≤ 0 by omega) dpos.le]

theorem square_gap {p q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hq0 : 17 ≤ q) (hqm : q%3=2) (hrm : r%3=2) (hmod : q%24=r%24)
    (hp : p%6=1) (h : (p+2)*cubes (q^2*r^2)=p*(q^2*r^2)+2) :
    4*(q+r) < (r-q)^2 := by
  have hcp := (Nat.coprime_primes hq hr).mpr hqr.ne
  rw [L3_cubes_mul _ _ ((hcp.pow_left _).pow_right _),low_count q 2 hq hqm (by decide) (by decide),
    low_count r 2 hr hrm (by decide) (by decide)] at h
  simp at h
  have hq1 : 1 ≤ q := hq.pos
  have hr1 : 1 ≤ r := hr.pos
  have oddq := hq.eq_two_or_odd
  rcases oddq with htwo|hodd
  · omega
  let m : ℤ := ((q:ℤ)+r)/2
  let t : ℤ := ((r:ℤ)-q)/2
  have hd : ((r-q:ℕ):ℤ)=(r:ℤ)-q := by omega
  have hm : (q:ℤ)=m-t := by dsimp [m,t]; omega
  have hr' : (r:ℤ)=m+t := by dsimp [m,t]; omega
  have modm : m%6=5 := by dsimp [m]; omega
  have h17 : 17≤m := by dsimp [m]; omega
  by_contra! hn
  have HH : ((r:ℤ)-q)^2 ≤ 4*((q:ℤ)+r) := by rw [←hd]; exact_mod_cast hn
  have ht : t^2 ≤ 2*m := by rw [hm,hr'] at HH; nlinarith only [HH]
  zify [hq1,hr1] at h
  apply gap_int m t p h17 ht (by exact_mod_cast hp) modm
  rw [←hm,←hr']
  linarith only [h]
end A123365DiagonalGap
