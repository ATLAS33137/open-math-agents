import A123365TwoPrime

namespace A123365SquareQuotient
open OMA.S_oeis_a123365 A123365TwoPrime A123365PrimePower

/-- The square case gives an integer quotient in both a linear and a quadratic identity. -/
theorem square_quotient {p q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hmq : q%3=2) (hmr : r%3=2) (hmp : p%3=1) (hsmall : 17≤q) (hlt : q<r)
    (hpc : p<2*q)
    (eqn : (p+2)*cubes (q^2*r^2)=p*(q^2*r^2)+2) :
    ∃ k : ℕ, k%6=3 ∧
        (p+2)*(q^2-q+1)=k*r^2+2*(r+1) ∧
        k*(r-1)=(q-1)*(2*q-p) ∧ 3*r^2<2*q^3 := by
  have cop := (Nat.coprime_primes hq hr).mpr hlt.ne
  rw [L3_cubes_mul _ _ ((cop.pow_left 2).pow_right 2),
      low_count q 2 hq hmq (by decide) (by decide),
      low_count r 2 hr hmr (by decide) (by decide)] at eqn
  simp only [Nat.reduceSubDiff,pow_one] at eqn
  let M := (p+2)*(q*(q-1)+1)
  let N := (q-1)*(2*q-p)
  have qm : q-1+1=q := by omega
  have rm : r-1+1=r := by omega
  have pm : 2*q-p+p=2*q := by omega
  have main : M*(r-1)=(N+2)*(r^2)-2 := by
    have t := congrArg (fun x : ℕ => x*q) qm
    have t2 := congrArg (fun x : ℕ => x*r) rm
    dsimp [N,M]
    zify [show 1≤q by omega,show 1≤r by omega,show p≤2*q by omega,
      show 2≤((q-1)*(2*q-p)+2)*r^2 by
        have ht : 1≤r^2 := Nat.one_le_pow _ _ (by omega)
        nlinarith only [ht,Nat.mul_le_mul_right (r^2) (show 2≤(q-1)*(2*q-p)+2 by omega)]] at eqn ⊢
    linear_combination -eqn
  have splitn : (N+2)*r^2-2=(N+2)*(r+1)*(r-1)+N := by
    zify [show 1≤r by omega,show 2≤(N+2)*r^2 by
      have ht : 1≤r^2 := Nat.one_le_pow _ _ (by omega)
      nlinarith only [ht,Nat.mul_le_mul_right (r^2) (show 2≤N+2 by omega)]]
    ring
  rw [splitn] at main
  have div : r-1 ∣ N := (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr (main ▸ dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := div
  have M_eq : M=k*r^2+2*(r+1) := by
    have cancel : (k*r^2+2*(r+1))*(r-1)=M*(r-1) := by
      rw [main,hk]
      zify [show 1≤r by omega]
      ring
    exact (Nat.eq_of_mul_eq_mul_right (by omega : 0<r-1) cancel).symm
  have q6 : q%6=5 := by have := hq.eq_two_or_odd; omega
  have r6 : r%6=5 := by have := hr.eq_two_or_odd; omega
  have p6 : p%6=1 := by have := hp.eq_two_or_odd; omega
  have mod6 := congrArg (fun x : ℕ => x%6) M_eq
  have q6' : (q-1)%6=4 := by omega
  simp [M,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,q6,r6,p6,q6'] at mod6
  have k6 : k%6=3 := by omega
  have qpoly : q^2-q+1=q*(q-1)+1 := by
    rw [pow_two,Nat.mul_sub_one]
  have upper : M<2*q^3 := by
    dsimp [M]
    have pc : p+2≤2*q := by omega
    have c : q*(q-1)+1<q*q := by
      have := congrArg (fun x : ℕ => q*x) qm
      nlinarith
    have H := Nat.mul_le_mul_right (q*(q-1)+1) pc
    have H' := Nat.mul_lt_mul_of_pos_left c (show 0<2*q by omega)
    nlinarith only [H,H']
  have hk3 : 3≤k := by omega
  have lt3 := Nat.mul_le_mul_right (r^2) hk3
  exact ⟨k,k6,qpoly ▸ M_eq,(mul_comm ..).trans hk.symm,by omega⟩

#print axioms square_quotient
end A123365SquareQuotient
