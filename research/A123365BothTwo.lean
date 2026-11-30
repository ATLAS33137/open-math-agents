import A123365PrimeRange

namespace A123365BothTwo
open A123365TwoPrime OMA.S_oeis_a123365

private theorem small_correction {q r X P : ℕ} (hq : 11≤q) (hr : r≤2*q^2)
    (hP : P≤2*q) (hX : q^8≤X) : P*r^2*(q^2+1)<X := by
  have h1 := Nat.pow_le_pow_left hr 2
  have h2 : 4*(q^2+1)≤5*q^2 := by nlinarith [Nat.pow_le_pow_left hq 2]
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul hP h1) h2
  have hp : 0<q^7 := pow_pos (by omega) _
  have h4 := Nat.mul_le_mul_right (q^7) hq
  nlinarith only [h3,h4,hX,hp]

private theorem big_correction {q r X Y P : ℕ} (hq : 11≤q) (hr : q≤r)
    (hP : P≤2*q) (hX : 5≤X) (hY : r^5≤Y) :
    P*(r^2+1)*(q^2*X+q^2+1) < 3*(X*Y) := by
  have qsq : 10≤q^2 := by nlinarith [Nat.pow_le_pow_left hq 2]
  have H2 : 5*(q^2*X+q^2+1)≤7*(q^2*X) := by nlinarith [Nat.mul_le_mul_left (q^2) hX]
  have H3 : 20*(r^2+1)≤21*r^2 := by nlinarith [Nat.pow_le_pow_left hq 2,Nat.pow_le_pow_left hr 2]
  have h := Nat.mul_le_mul (Nat.mul_le_mul hP H3) H2
  have hq3 := Nat.pow_le_pow_left hr 3
  have xcomp := Nat.mul_le_mul_right (r^2*X) hq3
  have ycomp := Nat.mul_le_mul_left X hY
  have pos : 0<X*Y := Nat.mul_pos (by omega) (by have := pow_pos (show 0<r by omega) 5; omega)
  nlinarith only [h,xcomp,ycomp,pos]

private theorem poly_bound {q : ℕ} (h : 2≤q) : q^2+q+1≤2*q^2 := by
  nlinarith only [Nat.mul_le_mul_left q h,h]

set_option maxHeartbeats 500000 in
/-- The smaller prime having exponent at least eight and the larger
at least five makes the cleared leading coefficient too small. -/
theorem large_smallprime_exponent {q r a b p : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hp : p%3=1) (hpc : p<2*q) (ratio : r≤2*q^2)
    (ha : a%3=2) (hb : b%3=2) (ha8 : 8≤a) (hb5 : 5≤b) :
    (p+2)*cubes (q^a*r^b)≠p*(q^a*r^b)+2 := by
  let X := q^a
  let Y := r^b
  let P := p+2
  let A := q^2+q+1
  let B := r^2+r+1
  have qpos := hq.pos
  have rpos := hr.pos
  have HH : P≤2*q := by dsimp [P]; omega
  have XX : q^8≤X := Nat.pow_le_pow_right qpos ha8
  have YY : r^5≤Y := Nat.pow_le_pow_right rpos hb5
  have x5 : 5≤X := by
    have h := Nat.pow_le_pow_left hlo 8
    norm_num at h
    omega
  have qsq : 2≤q^2 := by nlinarith [Nat.pow_le_pow_left hlo 2]
  have rsq : 2≤r^2 := by nlinarith [Nat.pow_le_pow_left hlt.le 2]
  have f := closed_count q a hq hq3
  have g := closed_count r b hr hr3
  simp [correction,ha,hb] at f g
  change A*cubes X=q^2*X+(q^2+1) at f
  change B*cubes Y=r^2*Y+(r^2+1) at g
  intro eqn
  have cop : q.Coprime r := (Nat.coprime_primes hq hr).2 (by omega)
  rw [L3_cubes_mul _ _ ((cop.pow_left a).pow_right b)] at eqn
  change P*(cubes X*cubes Y)=p*(X*Y)+2 at eqn
  let L := p*A*B
  let R := P*q^2*r^2
  let U := P*(r^2+1)*(q^2*X+q^2+1)
  let V := P*r^2*(q^2+1)*Y
  have fg := congrArg₂ (·*·) f g
  have bal : L*(X*Y)+2*(A*B)=R*(X*Y)+U+V := by
    dsimp [L,R,U,V]
    linear_combination P*fg - A*B*eqn
  have upperU : U<3*(X*Y) := big_correction hlo hlt.le HH x5 YY
  have upperV : V<X*Y := Nat.mul_lt_mul_of_pos_right (small_correction hlo ratio HH XX) (pow_pos rpos _)
  have low : 2*(A*B)<U := by
    have a2 : A≤2*q^2 := poly_bound (by omega)
    have b2 : B≤2*r^2 := poly_bound (by omega)
    have f1 := Nat.mul_le_mul a2 b2
    have f2 : 5*q^2 ≤ q^2*X+q^2+1 := by nlinarith only [Nat.mul_le_mul_left (q^2) x5]
    have f3 := Nat.mul_le_mul (Nat.mul_le_mul (show 2≤P by dsimp [P]; omega) (show r^2≤r^2+1 by omega)) f2
    have pos := Nat.mul_pos (show 0<q^2 by omega) (show 0<r^2 by omega)
    change 2*(A*B)<P*(r^2+1)*(q^2*X+q^2+1)
    nlinarith only [f1,f3,pos]
  have lr : R<L := by
    by_contra! h
    have := Nat.mul_le_mul_right (X*Y) h
    omega
  have rl : L<R+4 := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (X*Y) h
    rw [Nat.add_mul] at h'
    omega
  have q6 : q%6=5 := by have := hq.eq_two_or_odd; omega
  have r6 : r%6=5 := by have := hr.eq_two_or_odd; omega
  have hmod : (L+2)%6=R%6 := by
    dsimp [L,R,A,B,P]
    simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,q6,r6]
  omega

private theorem cube_bound {q a : ℕ} (hq : q.Prime) :
    cubes (q^a)≤q^a := by
  let : NeZero (q^a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  unfold cubes
  have H := Nat.card_le_card_of_injective
    ((↑) : Set.range (fun x : ZMod (q^a) => x^3) → ZMod (q^a)) Subtype.val_injective
  exact H.trans_eq (by rw [Nat.card_eq_fintype_card,ZMod.card])

private theorem single_exclude {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hlo : 11≤q) (hrlo : 11≤r) (hne : q≠r) (hq3 : q%3=2) (hr3 : r%3=2)
    (ha : a%3=2) (hb : b%3=2)
    (hc : (p+2)*cubes (q^a)*(r^2+1)<2*r^b) :
    (p+2)*cubes (q^a*r^b)≠p*(q^a*r^b)+2 := by
  have F := closed_count q a hq hq3
  have G := closed_count r b hr hr3
  simp [correction,ha,hb] at F G
  have C : 3≤cubes (q^a) := by
    have xx := Nat.pow_le_pow_right hq.pos (show 1≤a by omega)
    rw [pow_one] at xx
    have aa := poly_bound (q := q) (by omega)
    by_contra! h
    have h1 := Nat.mul_le_mul aa (show cubes (q^a)≤2 by omega)
    have h2 := Nat.mul_le_mul_left (q^2) (show 11≤q^a by omega)
    nlinarith only [h1,h2,F,sq_nonneg (q:ℤ)]
  let B := r^2+r+1
  let L := p*q^a*B
  let R := (p+2)*cubes (q^a)*r^2
  have low : 2*B<(p+2)*cubes (q^a)*(r^2+1) := by
    have h := Nat.mul_le_mul (show 2≤p+2 by omega) C
    have h' := Nat.mul_le_mul_right (r^2+1) h
    have h'' := poly_bound (q := r) (by omega)
    dsimp [B]; omega
  intro he
  have cop := (Nat.coprime_primes hq hr).2 hne
  rw [L3_cubes_mul _ _ ((cop.pow_left a).pow_right b)] at he
  have e : L*r^b+2*B=R*r^b+(p+2)*cubes (q^a)*(r^2+1) := by
    dsimp [L,R,B]
    linear_combination (p+2)*cubes (q^a)*G-(r^2+r+1)*he
  have step : R<L := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    omega
  have step' : L<R+2 := by
    by_contra! h
    have hi := Nat.mul_le_mul_right (r^b) h
    rw [Nat.add_mul] at hi
    omega
  have q2 : q%2=1 := by have := hq.eq_two_or_odd; omega
  have r2 : r%2=1 := by have := hr.eq_two_or_odd; omega
  have modF := congrArg (fun n : ℕ => n%2) F
  have odd : cubes (q^a)%2=1 := by simpa [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,q2] using modF
  have same : L%2=R%2 := by
    dsimp [L,R,B]
    simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,q2,r2,odd]
  omega

/-- The larger prime cannot have an exponent exceeding the smaller
prime's exponent by at least three. -/
theorem no_upward_gap {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hp : p%3=1) (hpc : p<2*q) (ha : a%3=2) (hb : b%3=2) (gap : a+3≤b) :
    (p+2)*cubes (q^a*r^b)≠p*(q^a*r^b)+2 := by
  apply single_exclude hq hr hlo (by omega) (by omega) hq3 hr3 ha hb
  have h1 := Nat.mul_le_mul (show p+2≤2*q by omega) (cube_bound hq (a := a))
  have h2 := Nat.mul_le_mul_right (r^2+1) h1
  have h3 : q*(r^2+1)<r^3 := by
    have h := Nat.mul_le_mul_right (r^2) (show q+1≤r by omega)
    have hh := Nat.mul_le_mul_left r (show 2≤r by omega)
    nlinarith only [h,hh,hlt]
  have h4 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hq.pos a)
  have h5 := Nat.mul_le_mul_left (r^3) (Nat.pow_le_pow_left hlt.le a)
  have h6 := Nat.pow_le_pow_right hr.pos gap
  rw [pow_add] at h6
  nlinarith only [h2,h4,h5,h6]

/-- With exponent two on the larger prime, the smaller prime's exponent
cannot be at least eight. -/
theorem no_two_tail {p q r a : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hp : p%3=1) (hpc : p<2*q) (ha : a%3=2) (ha8 : 8≤a) (ratio : r≤2*q^2) :
    (p+2)*cubes (q^a*r^2)≠p*(q^a*r^2)+2 := by
  rw [mul_comm (q^a) (r^2)]
  apply single_exclude hr hq (by omega) hlo (by omega) hr3 hq3 (by decide) ha
  have cap := Nat.mul_le_mul_right (q^2+1) (Nat.mul_le_mul_left (p+2) (cube_bound hr (a := 2)))
  have H := small_correction hlo ratio (show p+2≤2*q by omega) (Nat.pow_le_pow_right hq.pos ha8)
  omega

/-- All 2/2 exponent pairs reduce to the two absolute diagonal pairs.
There is no upper limit on either prime or either input exponent. -/
theorem exponent_pairs {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hp : p%3=1) (hpc : p<2*q) (ha : a%3=2) (hb : b%3=2)
    (e : (p+2)*cubes (q^a*r^b)=p*(q^a*r^b)+2) :
    (a=2 ∧ b=2) ∨ (a=5 ∧ b=5) := by
  have hge : ¬a+3≤b := fun h => no_upward_gap hq hr hq3 hr3 hlo hlt hp hpc ha hb h e
  obtain ⟨a',ha'⟩ : ∃ u, a=u+2 := ⟨a-2,by omega⟩
  obtain ⟨b',hb'⟩ : ∃ u, b=u+2 := ⟨b-2,by omega⟩
  have er := e
  rw [ha',hb'] at er
  have range := A123365PrimeRange.second_prime_bound hq hr (by omega) hq3 hr3 hp hpc er
  have ratio : r≤2*q^2 := by
    have m := Nat.mul_le_mul (Nat.sub_le (2*q) 1) (Nat.sub_le q 1)
    nlinarith only [range,m]
  by_cases big : 8≤a
  · exfalso
    by_cases bt : b=2
    · rw [bt] at e
      exact no_two_tail hq hr hq3 hr3 hlo hlt hp hpc ha big ratio e
    · exact large_smallprime_exponent hq hr hq3 hr3 hlo hlt hp hpc ratio ha hb big (by omega) e
  have hsmall : (a=2 ∧ b=2) ∨ (a=5 ∧ b=2) ∨ (a=5 ∧ b=5) := by omega
  rcases hsmall with h|⟨rfl,rfl⟩|h
  · exact Or.inl h
  · have H := congrArg (fun n : ℕ => n%3) e
    simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hp,hq3,hr3] at H
  · exact Or.inr h

end A123365BothTwo
