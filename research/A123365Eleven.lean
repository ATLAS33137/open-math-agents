import A123365ExponentBounds
import A123365PrimeRange

namespace A123365Eleven
open OMA.S_oeis_a123365 A123365TwoPrime A123365ExponentBounds A123365PrimeRange

private def numerical (q e : ℕ) := (q^2*q^e+correction q e)/(q^2+q+1)

private theorem numerical_eq (q e : ℕ) (hq : q.Prime) (hm : q%3=2) :
    numerical q e = cubes (q^e) := by
  unfold numerical
  rw [← closed_count q e hq hm,Nat.mul_div_cancel_left _ (by positivity)]

set_option maxHeartbeats 1000000 in
private theorem small_bound : ∀ p : Fin 22, ∀ r : Fin 211,
    ∀ i j : Fin 3, let u : ℤ := correction 11 i; let v : ℤ := correction r j
    let w := resultant p 11 r u v
    w.natAbs+((p.val+2:ℤ)*r.val^2*u).natAbs < 11^22 ∧
    w.natAbs+((p.val+2:ℤ)*11^2*v).natAbs < 11^22 := by decide +kernel

private theorem small_check : ∀ r : Fin 211, 11<r.val → r.val.Prime → r.val%3=2 →
    ∀ a b : Fin 22, 2≤a.val → 2≤b.val →
    let C := numerical 11 a*numerical r b
    let N := 11^a.val*r.val^b.val
    let t := (2*C-2)/(N-C)
    ¬(t.Prime ∧ t%3=1 ∧ (t+2)*C=t*N+2) := by decide +kernel

theorem eleven {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (pm : p%3=1)
    (rm : r%3=2) (hpr : p<22) (hr' : 11<r) (ha : 2≤a) (hb : 2≤b) :
    (p+2)*cubes (11^a*r^b) ≠ p*(11^a*r^b)+2 := by
  intro he
  have hd : 11≠r := by omega
  have he' := he
  rw [show a=(a-2)+2 by omega,show b=(b-2)+2 by omega] at he'
  have bound := second_prime_bound (by decide : Nat.Prime 11) hr hd (by decide) rm pm (by omega : p<2*11) he'
  norm_num at bound
  let P : Fin 22 := ⟨p,hpr⟩
  let R : Fin 211 := ⟨r,by omega⟩
  let I : Fin 3 := ⟨a%3,Nat.mod_lt _ (by decide)⟩
  let J : Fin 3 := ⟨b%3,Nat.mod_lt _ (by decide)⟩
  have sm := small_bound P R I J
  simp [P,R,I,J,correction] at sm
  have bd := bounds hp (by decide : Nat.Prime 11) hr pm (by decide) rm hd he
  dsimp only at bd
  simp [correction] at bd
  have a22 : a<22 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<11) h
    omega
  have b22 : b<22 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by omega : 0<r) h
    have h2 := Nat.pow_le_pow_left (by omega : 11≤r) 22
    omega
  let C := numerical 11 a*numerical r b
  let N := 11^a*r^b
  have ev : (p+2)*C=p*N+2 := by
    dsimp [C,N]
    rw [numerical_eq 11 a (by decide) (by decide),numerical_eq r b hr rm]
    rwa [L3_cubes_mul _ _ (((Nat.coprime_primes (by decide : Nat.Prime 11) hr).mpr hd).pow_left a |>.pow_right b)] at he
  have Nbig : 1<N := by
    dsimp [N]
    have h1 := Nat.pow_le_pow_right (by decide : 0<11) ha
    have h2 := Nat.pow_le_pow_right (by omega : 0<r) hb
    have := Nat.mul_le_mul h1 h2
    nlinarith
  have cn : C<N := by
    by_contra! hh
    nlinarith only [ev,Nbig,hh,Nat.mul_le_mul_left p hh]
  have cc : 1≤C := by
    by_contra! h
    have : C=0 := by omega
    simp [this] at ev
  have sub : 2*C-2=p*(N-C) := by
    rw [Nat.mul_sub]
    nlinarith [Nat.sub_add_cancel (show 2≤2*C by omega),Nat.sub_add_cancel (Nat.mul_le_mul_left p cn.le)]
  have t : (2*C-2)/(N-C)=p := by rw [sub,Nat.mul_div_cancel _ (by omega)]
  have bad := small_check R hr' hr rm ⟨a,a22⟩ ⟨b,b22⟩ ha hb
  exact bad ⟨t ▸ hp,t ▸ pm,t ▸ ev⟩

#print axioms eleven
end A123365Eleven
