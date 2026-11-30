import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace A395008SplitPrime

/-- Every eligible n has an odd prime divisor of n+1 distinct from 3. -/
theorem split_prime {n : ℕ} (hlo : 3<n) (he : n%8 ≠ 7) (hm : n%3=1) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n+1 := by
  have parts : ∃ s : ℕ, 1<s ∧ s%2=1 ∧ s ∣ n+1 := by
    by_cases h : n%2=0
    · exact ⟨n+1,by omega,by omega,dvd_rfl⟩
    by_cases h4 : n%4=1
    · exact ⟨(n+1)/2,by omega,by omega,2,by omega⟩
    · exact ⟨(n+1)/4,by omega,by omega,4,by omega⟩
  obtain ⟨s,hs,ho,hd⟩ := parts
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd (by omega : s≠1)
  have hpn := hps.trans hd
  exact ⟨p,hp,by rintro rfl; omega,by rintro rfl; omega,hpn⟩

variable {F : Type*} [Field F]

/-- An integral rotation with denominator divisible by a prime produces
an isotropic row modulo that prime. This identity gives the local obstruction
whenever the last entry of that row is nonzero (coordinates may be permuted). -/
theorem negative_norm_square {a b c x y z n : F} (hc : c≠0)
    (hrow : a^2+b^2+c^2=0) (hperp : a*x+b*y+c*z=0) (hn : x^2+y^2+z^2=n) :
    IsSquare (-n) := by
  refine ⟨(b*x-a*y)/c,?_⟩
  field_simp
  linear_combination c^2*hn - (x^2+y^2)*hrow + (a*x+b*y-c*z)*hperp

def Line {R : Type*} [CommRing R] (x y z a b c : R) : Prop :=
  (a≠0 ∨ b≠0 ∨ c≠0) ∧ a^2+b^2+c^2=0 ∧ a*x+b*y+c*z=0

/-- When the norm is -1, an isotropic line perpendicular to each input
vector is constructed explicitly in every field of odd characteristic. -/
theorem line_of_norm_neg_one {x y z : F} (h2 : (2:F)≠0)
    (hn : x^2+y^2+z^2= -1) : ∃ a b c, Line x y z a b c := by
  by_cases hxy : x=0 ∧ y=0
  · obtain ⟨rfl,rfl⟩ := hxy
    refine ⟨1,z,0,Or.inl one_ne_zero,?_,by ring⟩
    linear_combination hn
  let make (t : F) (ht : t^2=1) (hne : y+t*z*x≠0 ∨ -x+t*z*y≠0 ∨ -t*(x^2+y^2)≠0) :
      ∃ a b c, Line x y z a b c := by
    refine ⟨y+t*z*x,-x+t*z*y,-t*(x^2+y^2),hne,?_,by ring⟩
    linear_combination t^2*(x^2+y^2)*hn - (x^2+y^2)*ht
  by_cases hp : y+1*z*x≠0 ∨ -x+1*z*y≠0 ∨ -(1:F)*(x^2+y^2)≠0
  · exact make 1 (by ring) hp
  apply make (-1) (by ring)
  by_contra! hm
  push Not at hp
  apply hxy
  constructor
  · apply (mul_eq_zero.mp (show 2*x=0 by linear_combination -hp.2.1 - hm.2.1)).resolve_left h2
  · apply (mul_eq_zero.mp (show 2*y=0 by linear_combination hp.1 + hm.1)).resolve_left h2

/-- The obstruction at 3 holds for every nonzero candidate row. -/
theorem no_line_at_three (x y z a b c : ZMod 3)
    (hn : x^2+y^2+z^2=1) : ¬Line x y z a b c := by
  rintro ⟨hne,hr,hd⟩
  have non : ¬IsSquare (-(1 : ZMod 3)) := by
    rintro ⟨u,hu⟩
    have h : ∀ u : ZMod 3, -(1 : ZMod 3) ≠ u*u := by decide +kernel
    exact h u hu
  apply non
  rcases hne with ha|hb|hc
  · exact negative_norm_square ha (by linear_combination hr : b^2+c^2+a^2=0)
      (by linear_combination hd : b*y+c*z+a*x=0) (by linear_combination hn)
  · exact negative_norm_square hb (by linear_combination hr : c^2+a^2+b^2=0)
      (by linear_combination hd : c*z+a*x+b*y=0) (by linear_combination hn)
  · exact negative_norm_square hc hr hd hn

/-- One odd prime works locally for every representation of the same n. -/
theorem common_local_prime {n : ℕ} (hlo : 3<n) (he : n%8≠7) (hm : n%3=1) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠3 ∧ p ∣ n+1 ∧
      ∀ x y z : ZMod p, x^2+y^2+z^2=(n : ZMod p) → ∃ a b c, Line x y z a b c := by
  obtain ⟨p,hp,hp2,hp3,hd⟩ := split_prime hlo he hm
  let : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨p,hp,hp2,hp3,hd,?_⟩
  intro x y z hn
  have hcast := (ZMod.natCast_eq_zero_iff (n+1) p).2 hd
  rw [Nat.cast_add, Nat.cast_one] at hcast
  have htwo : (2 : ZMod p)≠0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdiv)
  apply line_of_norm_neg_one htwo
  linear_combination hn + hcast

end A395008SplitPrime
