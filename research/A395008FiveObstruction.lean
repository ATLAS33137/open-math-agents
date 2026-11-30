import Lean

namespace A395008FiveObstruction

private theorem modFive : ∀ a b c : Fin 5, (a.val+b.val+c.val)%5=0 →
    (a.val^2+b.val^2+c.val^2)%5=0 → a.val=0 ∧ b.val=0 ∧ c.val=0 := by decide +kernel

/-- A primitive numerator row of a rational rotation with denominator five
cannot preserve integrality on any point reducing to (1,1,1) mod five. -/
theorem rowObstruction (a b c : Int) (hs : (a+b+c)%5=0) (hn : (a^2+b^2+c^2)%5=0) :
    a%5=0 ∧ b%5=0 ∧ c%5=0 := by
  let A : Fin 5 := ⟨(a%5).toNat,by omega⟩
  let B : Fin 5 := ⟨(b%5).toNat,by omega⟩
  let C : Fin 5 := ⟨(c%5).toNat,by omega⟩
  have ha : (A.val : Int)=a%5 := by dsimp [A]; omega
  have hb : (B.val : Int)=b%5 := by dsimp [B]; omega
  have hc : (C.val : Int)=c%5 := by dsimp [C]; omega
  have h1 : ((A.val+B.val+C.val)%5 : Nat)=0 := by omega
  have square (x : Int) : x^2%5=(x%5)^2%5 := by
    have h := Int.mul_emod x x 5
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using h
  have h2 : ((A.val^2+B.val^2+C.val^2)%5 : Nat)=0 := by
    have h2a : ((A.val^2 : Nat) : Int)%5=a^2%5 := by rw [Int.natCast_pow,ha,square a]
    have h2b : ((B.val^2 : Nat) : Int)%5=b^2%5 := by rw [Int.natCast_pow,hb,square b]
    have h2c : ((C.val^2 : Nat) : Int)%5=c^2%5 := by rw [Int.natCast_pow,hc,square c]
    omega
  have h := modFive A B C h1 h2
  omega

theorem progressionFive (k a b c : Int) (hk : 5∣k)
    (hn : a^2+b^2+c^2=25) (hi : 5∣a*(6*k+1)+b*(3*k+1)+c) :
    5∣a ∧ 5∣b ∧ 5∣c := by
  obtain ⟨t,rfl⟩ := hk
  obtain ⟨u,hu⟩ := hi
  have he : a+b+c=5*(u-6*a*t-3*b*t) := by grind
  have hm := rowObstruction a b c (by rw [he]; simp) (by rw [hn]; decide)
  exact ⟨Int.dvd_of_emod_eq_zero hm.1,Int.dvd_of_emod_eq_zero hm.2.1,Int.dvd_of_emod_eq_zero hm.2.2⟩

theorem exampleNorm : 4683=3*7*223 ∧ 4683=61^2+31^2+1^2 ∧ 61%5=1 ∧ 31%5=1 ∧
    81*4683 < 148*(61-1)^2 ∧ 4683=47^2+43^2+25^2 ∧ 148*(47-25)^2≤81*4683 := by decide

#print axioms progressionFive
end A395008FiveObstruction
